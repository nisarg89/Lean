import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPZeroTest
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# Finite-call integral slot-LP extraction

This is an executable wrapper around Lax's uniform exact LP solver.
The first call gets the optimum value. Each of the `E` remaining calls
tests whether the next item-slot edge can be set to zero while remaining
on that optimum face. The result is a Boolean mask and its 0/1 vector.

The semantic statements below use the verified certificate parser and
certificate soundness. The zero-restricted network integrality theorem
connects those branch decisions to an integral optimal flow. A complete
algorithm correctness and TM2 polynomial-time composition theorem still
need to be proved.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotLPEdgeZeroing

open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open FairDivision.Optimization.LaxCertificateDecoder
open FairDivision.FE.SpernerRecordedSlotLPCode

/-- The exact output contract proved for Lax's uniform LP solver. -/
def SolverSpec (solve : List ℕ → List ℕ) : Prop :=
  ∀ (R E : ℕ) (P : Program ℚ R E),
    ∃ certificate : Certificate R E,
      solve (encodeProgram P) = encodeCertificate certificate ∧
        IsValidCertificate P certificate

/-- Decode one solver output without choosing any mathematical witness. -/
def solveCertificate (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) : Option (Certificate R E) :=
  readCertificate R E (solve (encodeProgram P))

/-- On exact solver outputs, the parser returns the actual valid witness. -/
theorem solveCertificate_spec (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ} (P : Program ℚ R E) :
    ∃ certificate : Certificate R E,
      solveCertificate solve P = some certificate ∧
        IsValidCertificate P certificate := by
  obtain ⟨certificate, hwords, hvalid⟩ := hsolve R E P
  refine ⟨certificate, ?_, hvalid⟩
  simp [solveCertificate, hwords, readCertificate_encode]

/-- The exact rational weak-duality calculation used to interpret
an optimal solver certificate as a global rational objective bound. -/
private theorem rational_weak_duality {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ) (y : Fin R → ℚ)
    (hx : PrimalFeasible P x) (hy : DualFeasible P y) :
    primalValue P x ≤ dualValue P y := by
  have htranspose :
      (∑ j : Fin E, columnValue P y j * x j) =
        ∑ i : Fin R, rowValue P x i * y i := by
    simp only [columnValue, rowValue, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    primalValue P x ≤ ∑ j : Fin E, columnValue P y j * x j :=
      Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j))
    _ = ∑ i : Fin R, rowValue P x i * y i := htranspose
    _ ≤ dualValue P y :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hx.2 i) (hy.1 i))

/-- A valid optimal certificate supplies its primal point and a rational
global upper bound on every feasible objective value. -/
theorem optimalCertificate_maxBound {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ) (y : Fin R → ℚ)
    (hvalid : IsValidCertificate P (.optimal x y)) :
    PrimalFeasible P x ∧
      ∀ z : Fin E → ℚ, PrimalFeasible P z →
        primalValue P z ≤ primalValue P x := by
  rcases hvalid with ⟨hx, hy, heq⟩
  refine ⟨hx, ?_⟩
  intro z hz
  calc
    primalValue P z ≤ dualValue P y := rational_weak_duality P z y hz hy
    _ = primalValue P x := heq.symm

/-- A feasible, bounded rational program cannot receive an
infeasible or unbounded valid solver tag. The hypotheses are on its real
interpretation, matching Lax's certificate soundness theorem. -/
theorem solveCertificate_optimal_of_feasible_bounded
    (solve : List ℕ → List ℕ) (hsolve : SolverSpec solve)
    {R E : ℕ} (P : Program ℚ R E)
    (hfeasible : IsFeasible (toReal P))
    (hbounded : IsBoundedAbove (toReal P)) :
    ∃ x : Fin E → ℚ, ∃ dual : Fin R → ℚ,
      solveCertificate solve P = some (.optimal x dual) ∧
      IsValidCertificate P (.optimal x dual) := by
  obtain ⟨certificate, hread, hvalid⟩ :=
    solveCertificate_spec solve hsolve P
  have hcorrect := Lax109476Proofs.Certificates.certificate_soundness
    R E P certificate hvalid
  cases certificate with
  | optimal x dual =>
      exact ⟨x, dual, hread, hvalid⟩
  | infeasible y =>
      exact False.elim (hcorrect hfeasible)
  | unbounded x d =>
      exact False.elim (hcorrect.2 hbounded)

/-- Add a single edge code to a computable zero mask. -/
def addZero {E : ℕ} (mask : Fin E → Bool) (j : Fin E) : Fin E → Bool :=
  fun k => mask k || decide (k = j)

/-- An optimal certificate for the zero test means that the candidate
zero-restricted optimum face is nonempty. Other tags return false. -/
def probeZero (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) (mask : Fin E → Bool)
    (j : Fin E) : Bool :=
  match solveCertificate solve (zeroTestProgram P M (addZero mask j)) with
  | some (.optimal _ _) => true
  | _ => false

/-- Both decisions are recorded. Keeping an explicit one-mask simplifies
the final mathematical induction: every processed edge is classified. -/
structure ZeroingState (E : ℕ) where
  zeros : Fin E → Bool
  ones : Fin E → Bool
  calls : ℕ

/-- The initial state has no classified edges. -/
def emptyState (E : ℕ) : ZeroingState E :=
  ⟨fun _ => false, fun _ => false, 0⟩

/-- Exactly one feasibility test classifies the next edge. -/
def step (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (state : ZeroingState E) (j : Fin E) : ZeroingState E :=
  if probeZero solve P M state.zeros j then
    ⟨addZero state.zeros j, state.ones, state.calls + 1⟩
  else
    ⟨state.zeros, addZero state.ones j, state.calls + 1⟩

/-- Process every edge once in the computable `Fin E` order. -/
def finalState (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) : ZeroingState E :=
  (List.finRange E).foldl
    (step solve P M) (emptyState E)

private theorem foldl_step_calls (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (xs : List (Fin E)) (state : ZeroingState E) :
    (xs.foldl (step solve P M) state).calls = state.calls + xs.length := by
  induction xs generalizing state with
  | nil => simp
  | cons j rest ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_cons]
      by_cases h : probeZero solve P M state.zeros j = true
      · simp [step, h]
        omega
      · simp [step, h]
        omega

/-- The state records exactly one probe for each edge. The first call that
obtains the optimum is outside this fold. -/
theorem finalState_calls (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ) :
    (finalState solve P M).calls = E := by
  simp [finalState, foldl_step_calls, emptyState]

/-- Once set, a zero decision is never removed. -/
private theorem step_preserves_zero (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (state : ZeroingState E) (j k : Fin E)
    (hk : state.zeros k = true) :
    (step solve P M state j).zeros k = true := by
  by_cases hp : probeZero solve P M state.zeros j
  · simp [step, hp, addZero, hk]
  · simpa [step, hp] using hk

/-- Once set, a one decision is never removed. -/
private theorem step_preserves_one (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (state : ZeroingState E) (j k : Fin E)
    (hk : state.ones k = true) :
    (step solve P M state j).ones k = true := by
  by_cases hp : probeZero solve P M state.zeros j
  · simpa [step, hp] using hk
  · simp [step, hp, addZero, hk]

/-- Each step classifies its current edge as zero or one. -/
private theorem step_classifies (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (state : ZeroingState E) (j : Fin E) :
    (step solve P M state j).zeros j = true ∨
      (step solve P M state j).ones j = true := by
  by_cases hp : probeZero solve P M state.zeros j
  · left
    simp [step, hp, addZero]
  · right
    simp [step, hp, addZero]

private theorem foldl_preserves_zero (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (xs : List (Fin E)) (state : ZeroingState E) (k : Fin E)
    (hk : state.zeros k = true) :
    (xs.foldl (step solve P M) state).zeros k = true := by
  induction xs generalizing state with
  | nil => simpa using hk
  | cons j rest ih =>
      rw [List.foldl_cons]
      exact ih _ (step_preserves_zero solve P M state j k hk)

private theorem foldl_preserves_one (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (xs : List (Fin E)) (state : ZeroingState E) (k : Fin E)
    (hk : state.ones k = true) :
    (xs.foldl (step solve P M) state).ones k = true := by
  induction xs generalizing state with
  | nil => simpa using hk
  | cons j rest ih =>
      rw [List.foldl_cons]
      exact ih _ (step_preserves_one solve P M state j k hk)

private theorem foldl_classifies_mem (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (xs : List (Fin E)) (state : ZeroingState E)
    (k : Fin E) (hk : k ∈ xs) :
    (xs.foldl (step solve P M) state).zeros k = true ∨
      (xs.foldl (step solve P M) state).ones k = true := by
  induction xs generalizing state with
  | nil => simp at hk
  | cons j rest ih =>
      rcases List.mem_cons.mp hk with rfl | hrest
      · rcases step_classifies solve P M state k with hzero | hone
        · left
          simpa only [List.foldl_cons] using
            foldl_preserves_zero solve P M rest (step solve P M state k) k hzero
        · right
          simpa only [List.foldl_cons] using
            foldl_preserves_one solve P M rest (step solve P M state k) k hone
      · simpa only [List.foldl_cons] using
          ih (step solve P M state j) hrest

/-- The finite edge sweep classifies every index. -/
theorem finalState_classifies (solve : List ℕ → List ℕ)
    {R E : ℕ} (P : Program ℚ R E) (M : ℚ) (j : Fin E) :
    (finalState solve P M).zeros j = true ∨
      (finalState solve P M).ones j = true := by
  have hj : j ∈ List.finRange E := by simp
  exact foldl_classifies_mem solve P M (List.finRange E) (emptyState E) j hj

/-- The zero decisions drive the returned rational vector. -/
def finalZeroMask (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) : Fin E → Bool :=
  (finalState solve P M).zeros

/-- Interpret the final mask as a rational 0/1 edge vector. -/
def zeroMaskVector {E : ℕ} (mask : Fin E → Bool) : Fin E → ℚ :=
  fun j => if mask j then 0 else 1

/-- The concrete finite-call extractor. `none` correctly represents an
infeasible or unbounded input; for a feasible bounded FE slot LP, the
first valid certificate must be optimal. -/
def extractIntegralVector (solve : List ℕ → List ℕ) {R E : ℕ}
    (P : Program ℚ R E) : Option (Fin E → ℚ) :=
  match solveCertificate solve P with
  | some (.optimal x _) =>
      some (zeroMaskVector (finalZeroMask solve P (primalValue P x)))
  | _ => none

/-- A rational feasible point casts to a feasible real point. -/
private theorem rational_feasible_toReal {R E : ℕ}
    (P : Program ℚ R E) (x : Fin E → ℚ)
    (hx : PrimalFeasible P x) :
    PrimalFeasible (toReal P) (realVector x) := by
  constructor
  · intro j
    change (0 : ℝ) ≤ (x j : ℝ)
    exact_mod_cast hx.1 j
  · intro i
    have hrow : rowValue (toReal P) (realVector x) i =
        ((rowValue P x i : ℚ) : ℝ) := by
      simp [rowValue, toReal, realVector]
    rw [hrow]
    change ((rowValue P x i : ℚ) : ℝ) ≤ (P.b i : ℝ)
    exact_mod_cast hx.2 i

private theorem rational_row_add_scale {R E : ℕ}
    (P : Program ℚ R E) (x d : Fin E → ℚ)
    (t : ℚ) (i : Fin R) :
    rowValue P (fun j => x j + t * d j) i =
      rowValue P x i + t * rowValue P d i := by
  unfold rowValue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem rational_objective_add_scale {R E : ℕ}
    (P : Program ℚ R E) (x d : Fin E → ℚ)
    (t : ℚ) :
    primalValue P (fun j => x j + t * d j) =
      primalValue P x + t * primalValue P d := by
  unfold primalValue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A rational improving recession direction contradicts any rational
upper bound on the objective. -/
private theorem rational_direction_not_bounded {R E : ℕ}
    (P : Program ℚ R E) (x d : Fin E → ℚ)
    (hx : PrimalFeasible P x)
    (hd : Lax109476.RecessionDirection.IsImprovingDirection P d)
    (B : ℚ) (hB : ∀ z, PrimalFeasible P z → primalValue P z ≤ B) :
    False := by
  have hbase := hB x hx
  have hpos : 0 < primalValue P d := hd.2.2
  let t : ℚ := (B - primalValue P x) / primalValue P d + 1
  have ht : 0 ≤ t := by
    dsimp [t]
    exact add_nonneg
      (div_nonneg (sub_nonneg.mpr hbase) (le_of_lt hpos))
      (by norm_num)
  let z : Fin E → ℚ := fun j => x j + t * d j
  have hz : PrimalFeasible P z := by
    refine ⟨fun j => add_nonneg (hx.1 j)
      (mul_nonneg ht (hd.1 j)), ?_⟩
    intro i
    change rowValue P (fun j => x j + t * d j) i ≤ P.b i
    rw [rational_row_add_scale]
    have hdir : t * rowValue P d i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht (hd.2.1 i)
    linarith [hx.2 i]
  have hzval : primalValue P z = B + primalValue P d := by
    change primalValue P (fun j => x j + t * d j) = _
    rw [rational_objective_add_scale]
    dsimp [t]
    field_simp [ne_of_gt hpos]
    ring
  have hbound := hB z hz
  rw [hzval] at hbound
  linarith

/-- Rational feasibility and boundedness alone force an optimal first
tag. This avoids a separate real-boundedness transport theorem. -/
theorem solveCertificate_optimal_of_rational_feasible_bounded
    (solve : List ℕ → List ℕ) (hsolve : SolverSpec solve)
    {R E : ℕ} (P : Program ℚ R E)
    (hfeasible : ∃ x : Fin E → ℚ, PrimalFeasible P x)
    (hbounded : ∃ B : ℚ,
      ∀ z : Fin E → ℚ,
        PrimalFeasible P z → primalValue P z ≤ B) :
    ∃ x : Fin E → ℚ, ∃ dual : Fin R → ℚ,
      solveCertificate solve P = some (.optimal x dual) ∧
      IsValidCertificate P (.optimal x dual) := by
  obtain ⟨certificate, hread, hvalid⟩ :=
    solveCertificate_spec solve hsolve P
  cases certificate with
  | optimal x dual =>
      exact ⟨x, dual, hread, hvalid⟩
  | infeasible y =>
      have hcorrect := Lax109476Proofs.Certificates.certificate_soundness
        R E P (.infeasible y) hvalid
      obtain ⟨x, hx⟩ := hfeasible
      exact False.elim (hcorrect
        ⟨realVector x, rational_feasible_toReal P x hx⟩)
  | unbounded x d =>
      obtain ⟨B, hB⟩ := hbounded
      exact False.elim (rational_direction_not_bounded
        P x d hvalid.1 hvalid.2 B hB)

/-- A positive zero probe produces a feasible rational point on the
candidate zero-restricted optimum face. -/
theorem probeZero_true_feasible (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (mask : Fin E → Bool) (j : Fin E)
    (hprobe : probeZero solve P M mask j = true) :
    ∃ x : Fin E → ℚ,
      ZeroTestFeasible P M (addZero mask j) x := by
  let T := zeroTestProgram P M (addZero mask j)
  obtain ⟨certificate, hread, hvalid⟩ := solveCertificate_spec solve hsolve T
  cases certificate with
  | optimal x y =>
      exact ⟨x, (zeroTestProgram_feasible_iff P M (addZero mask j) x).mp hvalid.1⟩
  | infeasible y =>
      simp [probeZero, T, hread] at hprobe
  | unbounded x d =>
      simp [probeZero, T, hread] at hprobe

/-- A negative probe excludes every rational feasible point in that
zero-restricted optimum face. A valid unbounded tag cannot arise because
the test program's objective is identically zero. -/
theorem probeZero_false_infeasible (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (mask : Fin E → Bool) (j : Fin E)
    (hprobe : probeZero solve P M mask j = false) :
    ¬ ∃ x : Fin E → ℚ,
      ZeroTestFeasible P M (addZero mask j) x := by
  let T := zeroTestProgram P M (addZero mask j)
  obtain ⟨certificate, hread, hvalid⟩ := solveCertificate_spec solve hsolve T
  cases certificate with
  | optimal x y =>
      simp [probeZero, T, hread] at hprobe
  | infeasible y =>
      have hreal := Lax109476Proofs.Certificates.certificate_soundness
        (R + (E + 1)) E T (.infeasible y) hvalid
      intro hx
      obtain ⟨x, hx⟩ := hx
      have hxT : PrimalFeasible T x :=
        (zeroTestProgram_feasible_iff P M (addZero mask j) x).mpr hx
      exact hreal ⟨realVector x, rational_feasible_toReal T x hxT⟩
  | unbounded x d =>
      have hpos := hvalid.2.2.2
      have hzero : primalValue T d = 0 := by
        simp [T, primalValue, zeroTestProgram]
      linarith

/-- A binary integral LP point on the optimum face. -/
def BinaryPoint {E : ℕ} (x : Fin E → ℚ) : Prop :=
  ∀ j, x j = 0 ∨ x j = 1

/-- The original LP optimum face, with selected coordinates zero. -/
def FacePoint {R E : ℕ} (P : Program ℚ R E)
    (M : ℚ) (mask : Fin E → Bool) (x : Fin E → ℚ) : Prop :=
  PrimalFeasible P x ∧ primalValue P x = M ∧
    ∀ j, mask j = true → x j = 0

/-- The FE network integrality theorem must supply this abstract interface:
any rational point on a zero-restricted optimum face has a binary integral
point on the same face. -/
def ZeroPreservingIntegrality {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ) : Prop :=
  ∀ mask : Fin E → Bool,
    (∃ x, ZeroTestFeasible P M mask x) →
      ∃ y, FacePoint P M mask y ∧ BinaryPoint y

private theorem addZero_true_iff {E : ℕ}
    (mask : Fin E → Bool) (j k : Fin E) :
    addZero mask j k = true ↔ mask k = true ∨ k = j := by
  by_cases h : k = j
  · subst k
    simp [addZero]
  · simp [addZero, h]

private theorem facePoint_restrict {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (mask : Fin E → Bool) (j : Fin E) (x : Fin E → ℚ)
    (hx : FacePoint P M (addZero mask j) x) :
    FacePoint P M mask x := by
  refine ⟨hx.1, hx.2.1, ?_⟩
  intro k hk
  exact hx.2.2 k ((addZero_true_iff mask j k).mpr (Or.inl hk))

private theorem facePoint_extend {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (mask : Fin E → Bool) (j : Fin E) (x : Fin E → ℚ)
    (hx : FacePoint P M mask x) (hj : x j = 0) :
    FacePoint P M (addZero mask j) x := by
  refine ⟨hx.1, hx.2.1, ?_⟩
  intro k hk
  rcases (addZero_true_iff mask j k).mp hk with hmask | rfl
  · exact hx.2.2 k hmask
  · exact hj

/-- A state has one binary optimum compatible with all chosen zeros. Every
chosen one is forced in *all* binary optima compatible with those zeros. -/
def CorrectState {R E : ℕ} (P : Program ℚ R E) (M : ℚ)
    (state : ZeroingState E) : Prop :=
  ∃ x : Fin E → ℚ,
    FacePoint P M state.zeros x ∧ BinaryPoint x ∧
      ∀ j, state.ones j = true →
        ∀ y, FacePoint P M state.zeros y → BinaryPoint y → y j = 1

/-- One certificate-driven edge decision preserves the mathematical
invariant, provided FE zero-restricted integrality supplies a binary point
when the new zero test succeeds. -/
theorem step_correct (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (hintegral : ZeroPreservingIntegrality P M)
    (state : ZeroingState E) (j : Fin E)
    (hstate : CorrectState P M state) :
    CorrectState P M (step solve P M state j) := by
  obtain ⟨w, hw, hwbin, hforced⟩ := hstate
  cases hprobe : probeZero solve P M state.zeros j with
  | true =>
      obtain ⟨x, hx⟩ := probeZero_true_feasible
        solve hsolve P M state.zeros j hprobe
      obtain ⟨y, hy, hybin⟩ := hintegral (addZero state.zeros j) ⟨x, hx⟩
      refine ⟨y, ?_, hybin, ?_⟩
      · simpa [step, hprobe] using hy
      · intro k hk z hz hzbin
        have hkold : state.ones k = true := by
          simpa [step, hprobe] using hk
        have hzold : FacePoint P M state.zeros z :=
          facePoint_restrict P M state.zeros j z
            (by simpa [step, hprobe] using hz)
        exact hforced k hkold z hzold hzbin
  | false =>
      refine ⟨w, ?_, hwbin, ?_⟩
      · simpa [step, hprobe] using hw
      · intro k hk z hz hzbin
        have hchoice : state.ones k = true ∨ k = j :=
          (addZero_true_iff state.ones j k).mp
            (by simpa [step, hprobe] using hk)
        rcases hchoice with hold | rfl
        · exact hforced k hold z
            (by simpa [step, hprobe] using hz) hzbin
        · rcases hzbin k with hz0 | hz1
          · have hzold : FacePoint P M state.zeros z := by
              simpa [step, hprobe] using hz
            have hznew : ZeroTestFeasible P M
                (addZero state.zeros k) z :=
              ⟨hzold.1, le_of_eq hzold.2.1.symm,
                (facePoint_extend P M state.zeros k z hzold hz0).2.2⟩
            exact False.elim ((probeZero_false_infeasible solve hsolve P M
              state.zeros k hprobe) ⟨z, hznew⟩)
          · exact hz1

private theorem foldl_correct (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (hintegral : ZeroPreservingIntegrality P M)
    (xs : List (Fin E)) (state : ZeroingState E)
    (hstate : CorrectState P M state) :
    CorrectState P M (xs.foldl (step solve P M) state) := by
  induction xs generalizing state with
  | nil => simpa using hstate
  | cons j rest ih =>
      rw [List.foldl_cons]
      exact ih _ (step_correct solve hsolve P M hintegral state j hstate)

/-- Once the initial integral optimum and zero-preserving integrality are
available, the concrete 0/1 vector is feasible and has the same optimum
value. This is a finite-call correctness theorem; it does not assert a
TM2 runtime bound. -/
theorem zeroMaskVector_correct (solve : List ℕ → List ℕ)
    (hsolve : SolverSpec solve) {R E : ℕ}
    (P : Program ℚ R E) (M : ℚ)
    (hintegral : ZeroPreservingIntegrality P M)
    (hinit : ∃ x : Fin E → ℚ,
      PrimalFeasible P x ∧ primalValue P x = M ∧ BinaryPoint x) :
    PrimalFeasible P (zeroMaskVector (finalZeroMask solve P M)) ∧
      primalValue P (zeroMaskVector (finalZeroMask solve P M)) = M ∧
      BinaryPoint (zeroMaskVector (finalZeroMask solve P M)) := by
  obtain ⟨x, hx, hxval, hxbin⟩ := hinit
  have hstart : CorrectState P M (emptyState E) := by
    refine ⟨x, ⟨hx, hxval, ?_⟩, hxbin, ?_⟩
    · intro j hj
      simp [emptyState] at hj
    · intro j hj
      simp [emptyState] at hj
  have hfinal : CorrectState P M (finalState solve P M) := by
    exact foldl_correct solve hsolve P M hintegral
      (List.finRange E) (emptyState E) hstart
  obtain ⟨w, hw, hwbin, hforced⟩ := hfinal
  have heq : zeroMaskVector (finalZeroMask solve P M) = w := by
    funext j
    have hclass := finalState_classifies solve P M j
    by_cases hz : (finalState solve P M).zeros j = true
    · simp [zeroMaskVector, finalZeroMask, hz, hw.2.2 j hz]
    · have hone : (finalState solve P M).ones j = true :=
        hclass.resolve_left hz
      have hwone := hforced j hone w hw hwbin
      simp [zeroMaskVector, finalZeroMask, hz, hwone]
  rw [heq]
  exact ⟨hw.1, hw.2.1, hwbin⟩

/-- A decoded optimal first response, together with the
zero-preserving-integrality interface, makes the executable extractor
return a feasible binary optimum. -/
theorem extractIntegralVector_correct_of_optimalCertificate
    (solve : List ℕ → List ℕ) (hsolve : SolverSpec solve)
    {R E : ℕ} (P : Program ℚ R E)
    (x : Fin E → ℚ) (dual : Fin R → ℚ)
    (hread : solveCertificate solve P = some (.optimal x dual))
    (hvalid : IsValidCertificate P (.optimal x dual))
    (hintegral : ZeroPreservingIntegrality P (primalValue P x)) :
    ∃ z : Fin E → ℚ,
      extractIntegralVector solve P = some z ∧
      PrimalFeasible P z ∧
      primalValue P z = primalValue P x ∧
      BinaryPoint z := by
  let M := primalValue P x
  have hx := (optimalCertificate_maxBound P x dual hvalid).1
  have hstart : ZeroTestFeasible P M (fun _ => false) x := by
    refine ⟨hx, le_refl _, ?_⟩
    intro j hj
    simp at hj
  obtain ⟨y, hy, hybinary⟩ := hintegral (fun _ => false) ⟨x, hstart⟩
  have hinit : ∃ y : Fin E → ℚ,
      PrimalFeasible P y ∧ primalValue P y = M ∧ BinaryPoint y :=
    ⟨y, hy.1, hy.2.1, hybinary⟩
  have hfinal := zeroMaskVector_correct solve hsolve P M hintegral hinit
  refine ⟨zeroMaskVector (finalZeroMask solve P M), ?_,
    hfinal.1, hfinal.2.1, hfinal.2.2⟩
  simp [extractIntegralVector, hread, M]

/-- Run the FE fixed-sign LP through the generic finite-code extractor,
then decode coordinates back to actual item-slot edges. -/
def extractRecordedSlotVector (solve : List ℕ → List ℕ)
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (sign : Fin m → Bool) :
    Option (SpernerRecordedSlotLPEdge n m → ℚ) :=
  (extractIntegralVector solve (program v alpha price eps sign)).map
    (LaxFiniteLP.fromFin (edgeEquiv n m))

/-- The wrapper makes one initial solver call and exactly one probe per
item-slot edge; this count does not yet charge encoding or decoding time. -/
def solverCallCount (E : ℕ) : ℕ := E + 1

end FairDivision.FE.SpernerRecordedSlotLPEdgeZeroing
