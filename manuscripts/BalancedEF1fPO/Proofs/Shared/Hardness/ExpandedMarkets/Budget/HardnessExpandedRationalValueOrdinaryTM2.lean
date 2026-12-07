import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValueFreshTM2
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRegisteredSliceRAM
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# Compute the fixed hardness scales on the ordinary source tape

The input is just the source size and its rational utility matrix.
The program computes the manuscript's polynomial copy count from fixed
d,T,C, emits the four literal dimension fields, and copies the matrix.
Composing the actual rational-market producer removes all prepared
count fields from its ordinary-input endpoint.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedRationalValueOrdinaryTM2

open ExpandedRationalValueFreshTM2
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.CandidateFrameSliceRAM Polynomial

abbrev Input := ExpandedRationalValueFreshTM2.Source

def words (a : Input) := a.n :: encodeRows a.u

def prepare (d T C₀ : ℕ) : Com :=
  .seq (.assign "expanded.source.n" (.get "expanded.source" (.lit 0)))
  (.seq (.assign "expanded.source.square"
    (.mul (.add (.var "expanded.source.n") (.lit 1)) (.add (.var "expanded.source.n") (.lit 1))))
  (.seq (.assign "expanded.source.interpolation"
    (.mul (.var "expanded.source.n") (.lit (2 * T - 1))))
  (.seq (.assign "expanded.source.k" (.mul (.lit d)
    (.add (.add (.add (.mul (.lit C₀) (.var "expanded.source.square")) (.lit (2 * T)))
      (.var "expanded.source.interpolation")) (.lit 2))))
  (.seq (.assign "expanded.source.tail.start" (.lit 1))
    (.assign "expanded.source.tail.count" (.sub (.var "minor.n") (.lit 1)))))))

def emit (T d : ℕ) : Com :=
  .seq (.write (.var "expanded.source.n"))
  (.seq (.write (.var "expanded.source.k"))
  (.seq (.write (.lit T))
  (.seq (.write (.lit d))
    (FairDivision.FE.RegisteredSliceRAM.program "expanded.source"
      "expanded.source.tail.start" "expanded.source.tail.count"))))

def program (d T C : ℕ) : Com :=
  .seq (loadFrame "expanded.source") (.seq (prepare d T C) (emit T d))

noncomputable def exponentPolynomial (d T C₀ : ℕ) : Polynomial ℕ :=
  2 * copyPolynomial d T C₀ + (X + 1) ^ 2 + X + C (d + 2 * T + C₀ + 100)

noncomputable def base (d T C : ℕ) (a : Input) :=
  FairDivision.FE.PolynomialBaseProgramTM2.base (exponentPolynomial d T C) (words a)

theorem source_parameters (a : Input) : a.n ≤ bitSize (words a) ∧
    (words a).length ≤ bitSize (words a) := by
  have h := Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hLen : (words a).length = 1 + 3 * (a.n * a.n) := by
    simp [words, Lax109476Proofs.WordDecoding.encodeRows_length, Nat.add_comm, Nat.mul_assoc]
  have hSelf := Nat.le_mul_self a.n
  exact ⟨by omega, h⟩

set_option maxHeartbeats 900000 in
/-- The actual fixed polynomial expression and every one of its
subexpressions fit the same explicitly polynomial-width base. -/
theorem program_spec (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) (a : Input) :
    Spec (base d T C a)
      (fun σ => σ = initEnv (fun name => if name = "expanded.source" then (words a).length else 0)
        ((words a).length :: words a))
      (program d T C) (fun _ τ => τ.out = inputWords d T C hd hT a)
      (25 * (words a).length + 160) := by
  let L := bitSize (words a)
  let B := base d T C a
  let K := expandedPolynomialCopyCount d T C a.n
  let S := (a.n + 1) ^ 2
  let I := a.n * (2 * T - 1)
  have hParams := source_parameters a
  have hnL : a.n ≤ L := hParams.1
  have hK : K ≤ (copyPolynomial d T C).eval L := by
    have hInterp := (interpolationCount_le_twice a.n T).trans (Nat.mul_le_mul_right (2 * T) hnL)
    simp only [copyPolynomial, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
    dsimp [K, expandedPolynomialCopyCount]
    apply Nat.mul_le_mul_left
    have hSquare : C * (a.n + 1) ^ 2 ≤ C * (L + 1) ^ 2 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hnL) 2)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * T) L]
    omega
  have hS : S ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ hnL) 2
  have hKS : C * S + 2 * T + I + 2 ≤ K := by
    exact Nat.le_mul_of_pos_left _ hd
  have hI : I ≤ K := by omega
  have hSmall (z : ℕ)
      (hz : Nat.size z ≤ (exponentPolynomial d T C).eval L) : z < B :=
    (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) hz)
  have hExpr (z : ℕ) (hz : z ≤ 2 * K + S + L + d + 2 * T + C + 50) : z < B := by
    apply hSmall
    apply (Lax109476Proofs.RationalSizeBounds.size_le_self _).trans
    simp [exponentPolynomial]
    nlinarith
  have hLength : (words a).length < B := hExpr _ (by have := hParams.2; omega)
  have hSourceNonempty : 0 < (words a).length := by simp [words]
  have hWords : ∀ u ∈ words a, u < B := by
    intro u hu
    apply hSmall
    have h := Lax109476Proofs.WordSolverSize.member_size_le hu
    simp [exponentPolynomial]
    omega
  have hSetup : Spec B (fun σ => σ.arrs "expanded.source" = words a ∧
      σ.vars "minor.n" = (words a).length) (prepare d T C)
      (fun σ τ => τ.arrs "expanded.source" = words a ∧
        τ.vars "expanded.source.n" = a.n ∧ τ.vars "expanded.source.k" = K ∧
        τ.vars "expanded.source.tail.start" = 1 ∧
        τ.vars "expanded.source.tail.count" = (words a).length - 1 ∧ τ.out = σ.out) 80 := by
    intro σ ⟨hA, hN⟩
    have hFirst : (words a)[0]? = some a.n := by simp [words]
    have hnB := hExpr a.n (by have := hParams.1; omega)
    have hnOneB := hExpr (a.n + 1) (by have := hParams.1; omega)
    have hSB := hExpr S (by omega)
    have hIB := hExpr I (by omega)
    have hKB := hExpr K (by omega)
    have hCSB := hExpr (C * S) (by omega)
    have hCSTB := hExpr (C * S + 2 * T) (by omega)
    have hCSTIB := hExpr (C * S + 2 * T + I) (by omega)
    have hCSTI2B := hExpr (C * S + 2 * T + I + 2) (by omega)
    have hdB := hExpr d (by omega)
    have hCB := hExpr C (by omega)
    have hTwoTB := hExpr (2 * T) (by omega)
    run_vcg
    all_goals simp_all [prepare, K, S, I, expandedPolynomialCopyCount, interpolationCount,
      Bop.apply_add, Bop.apply_sub, Bop.apply_mul, pow_two]
    all_goals first | omega | nlinarith
  intro σ hInit
  obtain ⟨υ, hLoad, hAυ, _, hOυ, hNυ⟩ :=
    (loadFrame_spec B "expanded.source" (words a) hLength hWords) σ
      ⟨by simp [hInit, initEnv], by simp [hInit, initEnv]⟩
  obtain ⟨ρ, hSet, hAρ, hNρ, hKρ, hSρ, hCρ, hOρ⟩ := hSetup υ ⟨hAυ, hNυ⟩
  let θN : Env := { ρ with out := ρ.out ++ [a.n] }
  let θK : Env := { θN with out := θN.out ++ [K] }
  let θT : Env := { θK with out := θK.out ++ [T] }
  let η : Env := { θT with out := θT.out ++ [d] }
  have hWriteN : Run B (.write (.var "expanded.source.n")) ρ θN 2 := by
    simpa only [θN, hNρ, Expr.size] using Run.write (evalB_var (B := B) (σ := ρ)
      (x := "expanded.source.n") (hNρ ▸ hExpr a.n (by omega)))
  have hKθN : θN.vars "expanded.source.k" = K := hKρ
  have hWriteK : Run B (.write (.var "expanded.source.k")) θN θK 2 := by
    simpa only [θK, hKθN, Expr.size] using Run.write (evalB_var (B := B) (σ := θN)
      (x := "expanded.source.k") (hKθN ▸ hExpr K (by omega)))
  have hWriteT : Run B (.write (.lit T)) θK θT 2 :=
    Run.write (evalB_lit (hExpr T (by omega)))
  have hWriteD : Run B (.write (.lit d)) θT η 2 :=
    Run.write (evalB_lit (hExpr d (by omega)))
  have hOη : η.out = ρ.out ++ [a.n, K, T, d] := by
    simp [η, θT, θK, θN, List.append_assoc]
  obtain ⟨τ, hSlice, hOut⟩ :=
    (FairDivision.FE.RegisteredSliceRAM.program_spec B "expanded.source"
      "expanded.source.tail.start" "expanded.source.tail.count" (words a) 1 ((words a).length - 1)
      (hExpr _ (by omega)) (by omega) (by omega)
      (by omega) hWords (by decide) (by decide)) η
      ⟨hAρ, hSρ, hCρ⟩
  refine ⟨τ, ?_, ?_⟩
  · have hRun := hLoad.seq (hSet.seq (hWriteN.seq (hWriteK.seq (hWriteT.seq (hWriteD.seq hSlice)))))
    exact hRun.mono (by omega)
  · change τ.out = inputWords d T C hd hT a
    rw [hOut, hOη, hOρ, hOυ, hInit]
    simp [inputWords, rawInput, ExpandedRationalValueFreshRAM.words,
      words, initEnv, K, List.append_assoc]

theorem prepare_finiteTuringPolytime (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) :
    FinitePolytime (fun a : Input => encode (words a))
      (fun a : Input => encode (inputWords d T C hd hT a)) id := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec words
    (inputWords d T C hd hT) id (program d T C)
    (fun a name => if name = "expanded.source" then (words a).length else 0)
    (exponentPolynomial d T C) (25 * X + 160) (fun a => 25 * (words a).length + 160)
  · intro a
    simp [exponentPolynomial]
  · exact program_spec d T C hd hT
  · intro a u hu
    have hBits := source_parameters a
    apply (Nat.lt_size_self u).trans_le
    apply Nat.pow_le_pow_right (by decide)
    rcases List.mem_cons.mp hu with rfl | hu
    · have h := Lax109476Proofs.RationalSizeBounds.size_le_self (words a).length
      simp [exponentPolynomial]
      omega
    · have h := Lax109476Proofs.WordSolverSize.member_size_le hu
      simp [exponentPolynomial]
      omega
  · intro a
    have h := (source_parameters a).2
    simp
    omega

/-- Ordinary source dimension/table to the exact expanded rational values,
including the physical computation of every fixed-scale count. -/
theorem ordinary_values_finiteTuringPolytime (d T C : ℕ) (hd : 0 < d) (hT : 0 < T) :
    FinitePolytime (fun a : Input => encode (words a)) encode (outputWords d T C hd hT) := by
  simpa [Function.comp_def] using FairDivision.Optimization.TM2HeterogeneousComposition.finite_comp
    (prepare_finiteTuringPolytime d T C hd hT)
    (ExpandedRationalValueFreshTM2.values_finiteTuringPolytime d T C hd hT)

end FairDivision.FE.Hardness.ExpandedRationalValueOrdinaryTM2
