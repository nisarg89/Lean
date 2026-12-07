import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.RationalReconstruction
import Lax109476Proofs.SolverOutputBounds

/-! A residual LP with a sufficiently small feasible residual has exact zero optimum. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax759944.BinaryWordEncoding Lax109476Proofs.SolverOutputBounds

def recoveryDenominator {m n : ℕ} (P : Program ℚ m n) : ℕ :=
  outputCap m n (2 ^ (2 * bitSize (encodeProgram P)))

def residualObjective {n : ℕ} (t : Fin n) (j : Fin n) : ℚ :=
  if j = t then -1 else 0

private theorem real_objective_eq_neg_residual {m n : ℕ} (P : Program ℚ m n)
    (t : Fin n) (hc : P.c = residualObjective t) (x : Fin n → ℝ) :
    primalValue (toReal P) x = -x t := by
  classical
  have h (j : Fin n) : (P.c j : ℝ) = if j = t then -1 else 0 := by
    rw [hc]
    by_cases h : j = t <;> simp [residualObjective, h]
  change (∑ j, (P.c j : ℝ) * x j) = -x t
  simp [h, ite_mul]

private theorem optimal_residual_certificate_of_feasible {m n : ℕ}
    (P : Program ℚ m n) (t : Fin n) (hc : P.c = residualObjective t)
    (hf : IsFeasible (toReal P)) (c : Certificate m n) (h : IsValidCertificate P c) :
    ∃ (x : Fin n → ℚ) (dual : Fin m → ℚ), c = .optimal x dual ∧
      IsPrimalOptimal (toReal P) (realVector x) := by
  have hcorrect := Lax109476Proofs.Certificates.certificate_soundness _ _ P c h
  cases c with
  | optimal x dual => exact ⟨x, dual, rfl, hcorrect⟩
  | infeasible dual => exact False.elim (hcorrect hf)
  | unbounded x d =>
    apply False.elim
    apply hcorrect.2
    refine ⟨0, fun y hy => ?_⟩
    rw [real_objective_eq_neg_residual P t hc]
    exact neg_nonpos.mpr (hy.1 t)

theorem exact_zero_residual_of_tiny_feasible {m n : ℕ} (P : Program ℚ m n)
    (t : Fin n) (hc : P.c = residualObjective t)
    (z : Fin n → ℚ) (hz : PrimalFeasible (toReal P) (realVector z))
    (hsmall : z t < 1 / (recoveryDenominator P : ℚ) ^ 2) :
    ∃ x : Fin n → ℚ, PrimalFeasible (toReal P) (realVector x) ∧ x t = 0 := by
  obtain ⟨c, hsolved, hvalid⟩ := Lax109476Proofs.CertificateSearch.solve_exists P
  obtain ⟨x, y, rfl, hopt⟩ :=
    optimal_residual_certificate_of_feasible P t hc ⟨_, hz⟩ c hvalid
  have hden := (solve_bounded P (.optimal x y) hsolved).1 t
  have hden' : (x t).den ≤ recoveryDenominator P := hden.2
  have hden0 : (0 : ℚ).den ≤ recoveryDenominator P := by
    simp [recoveryDenominator, outputCap]
  have hx_nonneg : 0 ≤ x t := by
    have h := hopt.1.1 t
    exact_mod_cast (show 0 ≤ (x t : ℝ) from h)
  have hx_le : x t ≤ z t := by
    have h := hopt.2 _ hz
    rw [real_objective_eq_neg_residual P t hc, real_objective_eq_neg_residual P t hc] at h
    exact_mod_cast (show (x t : ℝ) ≤ (z t : ℝ) from neg_le_neg_iff.mp h)
  refine ⟨x, hopt.1, ?_⟩
  by_contra hne
  have hgap := Lax109476Proofs.RationalReconstruction.rational_gap (x t) 0
    (recoveryDenominator P) hden' hden0 hne
  rw [sub_zero, abs_of_nonneg hx_nonneg] at hgap
  linarith

theorem uniform_solver_returns_zero_residual {m n : ℕ} (P : Program ℚ m n)
    (t : Fin n) (hc : P.c = residualObjective t)
    (z : Fin n → ℚ) (hz : PrimalFeasible (toReal P) (realVector z))
    (hsmall : z t < 1 / (recoveryDenominator P : ℚ) ^ 2) :
    ∃ (x : Fin n → ℚ) (dual : Fin m → ℚ),
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
        encodeCertificate (.optimal x dual) ∧
      PrimalFeasible (toReal P) (realVector x) ∧ x t = 0 := by
  obtain ⟨y, hy, hy0⟩ := exact_zero_residual_of_tiny_feasible P t hc z hz hsmall
  obtain ⟨c, hsolved, hvalid⟩ := Lax109476Proofs.RamUniformSolver.correct m n P
  obtain ⟨x, dual, rfl, hopt⟩ :=
    optimal_residual_certificate_of_feasible P t hc ⟨_, hz⟩ c hvalid
  have hnonneg : (0 : ℝ) ≤ (x t : ℝ) := hopt.1.1 t
  have hle := hopt.2 _ hy
  rw [real_objective_eq_neg_residual P t hc, real_objective_eq_neg_residual P t hc] at hle
  have hle' : (x t : ℝ) ≤ 0 := by
    simpa only [realVector, hy0, Rat.cast_zero] using neg_le_neg_iff.mp hle
  exact ⟨x, dual, hsolved, hopt.1, by exact_mod_cast le_antisymm hle' hnonneg⟩

end FairDivision.FE.MixedManna.DivisibleMembership
