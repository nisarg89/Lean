import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPHeight
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# Exact optimum and exact common point for the recorded-label LP

The published rational LP solver is applied to paired equality rows and the
negative coincidence coordinate. Nonnegativity bounds this maximization by
zero. Its returned optimal certificate supplies a rational optimum; the
existing support-reduction theorem supplies a basic optimum for the Gram
gap argument. No LP attainment or basicness premise is left to the caller.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotCommonLP

open FairDivision.FE Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476.RationalEncoding

/-- Paired equality rows for the actual integer standard-form LP. -/
noncomputable def program {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) :
    Program ℚ (rows n m + rows n m) (columns n m) where
  A r c := match (finSumFinEquiv.symm r : Fin (rows n m) ⊕ Fin (rows n m)) with
    | .inl i => (integerMatrix hn hmn v rho eps lam M₀ gamma delta T i c : ℚ)
    | .inr i => -(integerMatrix hn hmn v rho eps lam M₀ gamma delta T i c : ℚ)
  b r := match (finSumFinEquiv.symm r : Fin (rows n m) ⊕ Fin (rows n m)) with
    | .inl i => (integerRhs hn hmn v rho eps lam M₀ gamma delta T i : ℚ)
    | .inr i => -(integerRhs hn hmn v rho eps lam M₀ gamma delta T i : ℚ)
  c j := if j = objectiveColumn n m then -1 else 0

theorem primal_feasible_iff {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (z : Fin (columns n m) → ℚ) :
    PrimalFeasible (program hn hmn v rho eps lam M₀ gamma delta T) z ↔
      StandardFeasible ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map
        (Int.castRingHom ℚ))
        (fun r => (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ)) z := by
  constructor
  · rintro ⟨hpos, hrows⟩
    refine ⟨hpos, ?_⟩
    funext i
    have hupper := hrows (finSumFinEquiv (.inl i))
    have hlower := hrows (finSumFinEquiv (.inr i))
    simp only [rowValue,program,Equiv.symm_apply_apply,
      neg_mul,Finset.sum_neg_distrib] at hupper hlower
    change (∑ j : Fin (columns n m),
      (integerMatrix hn hmn v rho eps lam M₀ gamma delta T i j : ℚ) * z j) =
        (integerRhs hn hmn v rho eps lam M₀ gamma delta T i : ℚ)
    apply le_antisymm hupper
    linarith only [hlower]
  · rintro ⟨hpos, heq⟩
    refine ⟨hpos, ?_⟩
    intro r
    have hrow (i : Fin (rows n m)) := congrFun heq i
    cases hr : (finSumFinEquiv.symm r : Fin (rows n m) ⊕ Fin (rows n m)) with
    | inl i => simpa [rowValue, program, hr, Matrix.mulVec_apply_eq_sum] using (hrow i).le
    | inr i => simpa [rowValue, program, hr, Matrix.mulVec_apply_eq_sum,
        Finset.sum_neg_distrib, neg_mul] using neg_le_neg (hrow i).ge

@[simp] theorem program_value {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (z : Fin (columns n m) → ℚ) :
    primalValue (program hn hmn v rho eps lam M₀ gamma delta T) z = -z (objectiveColumn n m) := by
  simp [primalValue, program]

/-- The actual solver returns an optimum on every nonempty common LP. -/
theorem solve_optimal {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (hfeasible : ∃ z, PrimalFeasible (program hn hmn v rho eps lam M₀ gamma delta T) z) :
    ∃ primal dual,
      Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram (program hn hmn v rho eps lam M₀ gamma delta T)) =
          encodeCertificate (.optimal primal dual) ∧
      IsValidCertificate (program hn hmn v rho eps lam M₀ gamma delta T) (.optimal primal dual) := by
  let P := program hn hmn v rho eps lam M₀ gamma delta T
  have hreal : IsFeasible (toReal P) := by
    obtain ⟨z, hz⟩ := hfeasible
    refine ⟨realVector z, ?_, ?_⟩
    · intro j
      change (0 : ℝ) ≤ (z j : ℝ)
      exact Rat.cast_nonneg.mpr (hz.1 j)
    · intro i
      have h := hz.2 i
      simpa [rowValue, toReal, realVector] using (show
        ((rowValue P z i : ℚ) : ℝ) ≤ (P.b i : ℝ) by exact_mod_cast h)
  have hbounded : IsBoundedAbove (toReal P) := by
    refine ⟨0, ?_⟩
    intro z hz
    have hj := hz.1 (objectiveColumn n m)
    have hValue : primalValue (toReal P) z =
        (toReal P).c (objectiveColumn n m) * z (objectiveColumn n m) := by
      exact Fintype.sum_eq_single (objectiveColumn n m) (by
        intro j hjne
        simp [P,toReal,program,hjne])
    rw [hValue]
    simpa [P,program,toReal] using neg_nonpos.mpr hj
  obtain ⟨certificate, hword, hvalid⟩ := Lax109476Proofs.RamUniformSolver.correct
    (rows n m + rows n m) (columns n m) P
  cases certificate with
  | optimal primal dual => exact ⟨primal, dual, hword, hvalid⟩
  | infeasible dual =>
      exact False.elim ((Lax109476Proofs.Certificates.certificate_soundness _ _ P
        (.infeasible dual) hvalid) hreal)
  | unbounded primal direction =>
      exact False.elim ((Lax109476Proofs.Certificates.certificate_soundness _ _ P
        (.unbounded primal direction) hvalid).2 hbounded)

/-- Every valid optimal certificate also minimizes the rational standard
coincidence coordinate. This step uses the same exact rational duality as
the imported solver certificate. -/
theorem valid_optimal_minimizes {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (primal : Fin (columns n m) → ℚ)
    (dual : Fin (rows n m + rows n m) → ℚ)
    (hvalid : IsValidCertificate (program hn hmn v rho eps lam M₀ gamma delta T)
      (.optimal primal dual)) :
    IsOptimalStandardSolution
      ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map (Int.castRingHom ℚ))
      (fun r => (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ))
      (fun j => if j = objectiveColumn n m then -1 else 0) primal := by
  let P := program hn hmn v rho eps lam M₀ gamma delta T
  have hreal := Lax109476Proofs.Certificates.certificate_soundness _ _ P
    (.optimal primal dual) hvalid
  refine ⟨(primal_feasible_iff hn hmn v rho eps lam M₀ gamma delta T primal).mp hvalid.1, ?_⟩
  intro z hz
  have hzP := (primal_feasible_iff hn hmn v rho eps lam M₀ gamma delta T z).mpr hz
  have hzR : PrimalFeasible (toReal P) (realVector z) := by
    constructor
    · intro j
      change (0 : ℝ) ≤ (z j : ℝ)
      exact Rat.cast_nonneg.mpr (hzP.1 j)
    · intro i
      simpa [rowValue, toReal, realVector] using (show
        ((rowValue P z i : ℚ) : ℝ) ≤ (P.b i : ℝ) by exact_mod_cast hzP.2 i)
  have h := hreal.2 (realVector z) hzR
  have hQ : primalValue P z ≤ primalValue P primal := by
    exact_mod_cast (show ((primalValue P z : ℚ) : ℝ) ≤
      ((primalValue P primal : ℚ) : ℝ) by simpa [primalValue, toReal, realVector] using h)
  simpa only [P, primalValue, program, standardObjective] using hQ

/-- A near-coincident feasible point produces a basic feasible point with
exactly zero coincidence, using the mesh chosen from the original input. -/
theorem exists_basic_zero_of_near {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (x₀ : Var n m → ℚ)
    (hx₀ : Feasible hn hmn v rho eps lam M₀ gamma delta T x₀)
    (hnear : x₀ objectiveVar ≤ (2 * (n : ℚ)) / (mesh v rho eps lam M₀ gamma delta : ℚ)) :
    ∃ z : Fin (columns n m) → ℚ,
      StandardFeasible ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map (Int.castRingHom ℚ))
        (fun r => (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ)) z ∧
      IsBasicStandardSolution ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map
        (Int.castRingHom ℚ)) z ∧ z (objectiveColumn n m) = 0 := by
  let A := matrix hn hmn v rho eps lam M₀ gamma delta T
  let b := rhs hn hmn v rho eps lam M₀ gamma delta T
  let z₀ : Fin (columns n m) → ℚ := weakSlackEncode A b (x₀ ∘ varEquiv n m) ∘
    weakSlackFinEquiv (rows n m) (freeColumns n m)
  have hz₀ : StandardFeasible (weakSlackFinMatrix A) b z₀ := by
    apply (weakSlackFin_feasible_iff A b z₀).mpr
    simpa [z₀, Function.comp_def] using weakSlackEncode_feasible A b
      (x₀ ∘ varEquiv n m)
      ((weak_feasible_iff hn hmn v rho eps lam M₀ gamma delta T x₀).mpr hx₀)
  have hz₀I := (integer_standard_feasible_iff hn hmn v rho eps lam M₀ gamma delta T z₀).mpr hz₀
  have ht₀ : z₀ (objectiveColumn n m) = x₀ objectiveVar := by
    rw [objective_slack_eq hn hmn v rho eps lam M₀ gamma delta T z₀ hz₀]
    simp [z₀, weakSlackDecode, weakSlackEncode, Function.comp_def,
      posPart_sub_negPart]
  obtain ⟨primal, dual, _, hvalid⟩ := solve_optimal hn hmn v rho eps lam M₀ gamma delta T
    ⟨z₀, (primal_feasible_iff hn hmn v rho eps lam M₀ gamma delta T z₀).mpr hz₀I⟩
  obtain ⟨z, hz, hbasic⟩ := exists_optimal_basic_standard_solution
    ((integerMatrix hn hmn v rho eps lam M₀ gamma delta T).map (Int.castRingHom ℚ))
    (fun r => (integerRhs hn hmn v rho eps lam M₀ gamma delta T r : ℚ))
    (fun j => if j = objectiveColumn n m then -1 else 0)
    ⟨primal, valid_optimal_minimizes hn hmn v rho eps lam M₀ gamma delta T primal dual hvalid⟩
  refine ⟨z, hz.1, hbasic, ?_⟩
  have hminimal := hz.2 z₀ hz₀I
  simp only [standardObjective, ite_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hminimal
  have hsmall := mesh_below_gap v rho eps lam M₀ gamma delta
  have hgap := basic_integer_standard_coordinate_zero_or_ge_uniform
    (integerMatrix hn hmn v rho eps lam M₀ gamma delta T)
    (integerRhs hn hmn v rho eps lam M₀ gamma delta T) z (objectiveColumn n m)
    (integerBound v rho eps lam M₀ gamma delta)
    (integer_matrix_bound hn hmn v rho eps lam M₀ gamma delta T) hz.1 hbasic
  rcases hgap with hzero | hpositive
  · exact hzero
  · have hden : ((rows n m).factorial : ℚ) *
        (rows n m * integerBound v rho eps lam M₀ gamma delta ^ 2 + 1 : ℕ) ^ rows n m =
        (gramGapDenominator (rows n m) (integerBound v rho eps lam M₀ gamma delta) : ℚ) := by
      simp [gramGapDenominator]
    rw [hden] at hpositive
    rw [ht₀] at hminimal
    linarith

/-- Final exact common-point implication with actual integer matrix,
actual solver existence and the original simplex constraints discharged. -/
theorem exists_common_simplex_of_near {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (x₀ : Var n m → ℚ)
    (hx₀ : Feasible hn hmn v rho eps lam M₀ gamma delta T x₀)
    (hnear : x₀ objectiveVar ≤ (2 * (n : ℚ)) / (mesh v rho eps lam M₀ gamma delta : ℚ)) :
    ∃ w : Fin n → ℚ, InSimplex w ∧
      ∀ i, SpernerRecordedSlotCommonValid hn hmn v rho eps lam M₀ gamma delta i (T i) w := by
  obtain ⟨z, hzI, _, ht⟩ := exists_basic_zero_of_near hn hmn v rho eps lam M₀ gamma delta T x₀ hx₀ hnear
  have hz := (integer_standard_feasible_iff hn hmn v rho eps lam M₀ gamma delta T z).mp hzI
  let x : Var n m → ℚ := weakSlackDecode (z ∘ (weakSlackFinEquiv _ _).symm) ∘ (varEquiv n m).symm
  have hx : Feasible hn hmn v rho eps lam M₀ gamma delta T x := by
    apply (weak_feasible_iff hn hmn v rho eps lam M₀ gamma delta T x).mp
    have h := weakSlackDecode_feasible _ _ _ ((weakSlackFin_feasible_iff _ _ z).mp hz)
    simpa [x, Function.comp_def] using h
  have hdecoded := (feasible_iff hn hmn v rho eps lam M₀ gamma delta T x).mp hx
  have hxzero : x objectiveVar = 0 := by
    simpa only [x] using
      ((objective_slack_eq hn hmn v rho eps lam M₀ gamma delta T z hz).symm.trans ht)
  let first : Fin n := ⟨0, hn⟩
  refine ⟨weights x first, hdecoded.2 first, ?_⟩
  intro i
  have hsame : weights x i = weights x first :=
    commonLabelFeasible_zero _ (weights x) (auxiliary x) (hxzero ▸ hdecoded.1) i first
  rw [← hsame]
  exact spernerRecordedSlotCommonQ_sound hn hmn v rho eps lam M₀ gamma delta T i
    (weights x i) (auxiliary x i) (hdecoded.1.2.1 i)

end FairDivision.FE.SpernerRecordedSlotCommonLP
