import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerFiniteDiagonalKKT

/-!
# KKT soundness for the concrete FE rational selected-price program

The manuscript records active inequalities and nonnegative multipliers at
the exact rational quadratic-program output. This adapter identifies those
finite rows with the literal FE program and uses the field-generic diagonal
KKT theorem. It proves *rational* global optimality. Lifting the same KKT
certificate to all real feasible points, hence identifying the unique real
selected dual, is the next separate bridge.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A concrete rational active-set certificate establishes exact optimality
of the manuscript's selected-price QP at the query weight. -/
theorem SpernerRationalQPKKT.optimal_rational {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (hlam : 0 ≤ lam)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y) :
    IsSpernerRationalQPOptimum v
      (spernerRationalWeight n rho w) M₀ lam y := by
  refine ⟨(spernerQPMatrixFeasible_iff v rho M₀ w y).mp
    cert.feasible, ?_⟩
  intro x hx
  have hxMatrix : SpernerQPMatrixFeasible v rho M₀ w x :=
    (spernerQPMatrixFeasible_iff v rho M₀ w x).mpr hx
  have hQ : ∀ col : SpernerQPVar n m,
      0 ≤ spernerQPQuadratic lam col := by
    intro col
    cases col <;> simp [spernerQPQuadratic] <;> linarith
  have hmu : ∀ r : cert.active, 0 ≤ cert.multiplier r.1 := by
    intro r
    exact cert.multiplier_nonneg r.1 r.2
  have hstation : ∀ col : SpernerQPVar n m,
      spernerQPQuadratic lam col * spernerQPVarValue y col +
        spernerQPLinear col =
      ∑ r : cert.active,
        cert.multiplier r.1 * spernerQPRowCoefficient r.1 col := by
    intro col
    exact (cert.stationary col).trans
      (Finset.sum_coe_sort cert.active
        (fun row => cert.multiplier row *
          spernerQPRowCoefficient row col)).symm
  have hactive : ∀ r : cert.active,
      (∑ col : SpernerQPVar n m,
        spernerQPRowCoefficient r.1 col * spernerQPVarValue y col) =
      (spernerQPRhs v rho M₀ r.1).eval w := by
    intro r
    rw [← spernerQPRowValue_eq_matrix]
    exact cert.tight r.1 r.2
  have hfeasible : ∀ r : cert.active,
      (spernerQPRhs v rho M₀ r.1).eval w ≤
        ∑ col : SpernerQPVar n m,
          spernerQPRowCoefficient r.1 col * spernerQPVarValue x col := by
    intro r
    rw [← spernerQPRowValue_eq_matrix]
    exact hxMatrix r.1
  have hmin := finiteDiagonalQuadratic_kkt_sufficient
    (spernerQPQuadratic lam) spernerQPLinear
    (fun r : cert.active => spernerQPRowCoefficient r.1)
    (fun r : cert.active => (spernerQPRhs v rho M₀ r.1).eval w)
    (spernerQPVarValue y) (spernerQPVarValue x)
    (fun r : cert.active => cert.multiplier r.1)
    hQ hmu hstation hactive hfeasible
  change spernerQPMatrixObjective lam y ≤
    spernerQPMatrixObjective lam x at hmin
  simpa only [spernerQPMatrixObjective_eq] using hmin

end FairDivision.FE
