import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightActiveKKT
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPActiveSetFromGap

/-!
# Exact FE KKT LP after rational active-row detection

A feasible approximate QP point is canonicalized in its positive-part
coordinates. Its literal rational row slacks define a finite detected set.
The strong-convexity objective-gap theorem proves this set is exactly the
set of tight rows at the selected rational KKT point. The all-tight KKT
certificate then makes the resulting fixed-active-set LP feasible.

This file proves correctness of the recovered LP instance. The cost of
producing the approximation, performing comparisons, and solving the LP is
handled by separate runtime modules.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- All rows whose canonicalized approximate slack is below the rational
separation threshold. This is a finite exact-comparison operation. -/
noncomputable def spernerQPDetectedTightRows {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) : Finset (SpernerQPRow n m) := by
  classical
  exact Finset.univ.filter (fun row =>
    spernerQPRowValue row (spernerQPPositivePart x) -
      (spernerQPRhs v rho M₀ row).eval w ≤
      ((1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2) / 2)

/-- The approximate-point test returns exactly all tight rows whenever
the objective gap is below the stated rational resolution. -/
theorem spernerQPDetectedTightRows_eq_of_objective_gap
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (η : ℚ) (hη : 0 < η)
    (hresolution : 4 * η <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η ^ 2) :
    spernerQPDetectedTightRows v rho M₀ w x D C =
      spernerQPTightRows v rho M₀ w y := by
  classical
  obtain ⟨_, hiff⟩ := cert.active_from_objective_gap
    v rho M₀ lam w y x hM₀ hlam D C hD hC
    hcoord hrhs η hη hresolution hx hsmall
  apply spernerQPTightRows_eq_of_classifier
  intro row
  simpa only [spernerQPDetectedTightRows, Finset.mem_filter,
    Finset.mem_univ, true_and] using (hiff row).symm

/-- The exact LP constructed from the detected rows is feasible.
Any correct LP solver may now return a rational KKT certificate. -/
theorem spernerQPKKTNonnegativeLP_feasible_of_objective_gap
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (η : ℚ) (hη : 0 < η)
    (hresolution : 4 * η <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η ^ 2)
    (rows : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m)
      (spernerQPDetectedTightRows v rho M₀ w x D C) ≃ Fin r)
    (vars : FiniteKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m)
      (spernerQPDetectedTightRows v rho M₀ w x D C) ≃ Fin s) :
    ∃ z : Fin s → ℚ,
      PrimalFeasible
        (spernerQPKKTNonnegativeLP v rho M₀ lam w
          (spernerQPDetectedTightRows v rho M₀ w x D C)
          rows vars) z := by
  classical
  obtain ⟨_, hiff⟩ := cert.active_from_objective_gap
    v rho M₀ lam w y x hM₀ hlam D C hD hC
    hcoord hrhs η hη hresolution hx hsmall
  apply spernerQPKKTNonnegativeLP_feasible_of_detected_tight_rows
    v rho M₀ lam w y cert
    (spernerQPDetectedTightRows v rho M₀ w x D C)
    (by
      intro row
      simpa only [spernerQPDetectedTightRows, Finset.mem_filter,
        Finset.mem_univ, true_and] using (hiff row).symm)
    rows vars

end FairDivision.FE
