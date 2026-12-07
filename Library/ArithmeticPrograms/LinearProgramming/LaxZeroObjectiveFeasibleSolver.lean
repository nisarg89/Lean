import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# Feasible zero-objective rational LPs return optimal certificates

This shared bridge applies the published solver's total correctness and
certificate soundness. A rational feasible point excludes the infeasible
tag; a zero objective excludes the unbounded tag. It is independent of
FE's choice between compact and padded KKT representations.

This file is
-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.LinearProgram
open Lax109476.RationalCertificates
open Lax109476.RationalEncoding

private theorem rational_primal_feasible_toReal {r s : ℕ}
    (P : Program ℚ r s) (x : Fin s → ℚ)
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

/-- The actual exact solver returns a valid optimal primal/dual pair on
every feasible rational LP with a zero cost vector. -/
theorem solve_zero_objective_optimal_of_feasible {r s : ℕ}
    (P : Program ℚ r s)
    (hcost : ∀ j, P.c j = 0)
    (hfeasible : ∃ x : Fin s → ℚ, PrimalFeasible P x) :
    ∃ x : Fin s → ℚ, ∃ dual : Fin r → ℚ,
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
        encodeCertificate (.optimal x dual) ∧
      IsValidCertificate P (.optimal x dual) := by
  obtain ⟨x₀, hx₀⟩ := hfeasible
  have hreal : IsFeasible (toReal P) :=
    ⟨realVector x₀, rational_primal_feasible_toReal P x₀ hx₀⟩
  have hbounded : IsBoundedAbove (toReal P) := by
    refine ⟨0, ?_⟩
    intro x _
    simp [primalValue, toReal, hcost]
  obtain ⟨certificate, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct r s P
  cases certificate with
  | optimal x dual => exact ⟨x, dual, hwords, hvalid⟩
  | infeasible dual =>
      have hcorrect := Lax109476Proofs.Certificates.certificate_soundness
        r s P (.infeasible dual) hvalid
      exact False.elim (hcorrect hreal)
  | unbounded x direction =>
      have hcorrect := Lax109476Proofs.Certificates.certificate_soundness
        r s P (.unbounded x direction) hvalid
      exact False.elim (hcorrect.2 hbounded)

end FairDivision.Optimization
