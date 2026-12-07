import BalancedEF1fPO.Proofs.Shared.Verification.Rational.FiniteDiagonalQPStrongGap
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTSound

/-!
# Quantitative coordinate recovery from the concrete FE QP KKT witness

The selected-price program is strictly convex in its row-potential and price
coordinates. This adapter applies the finite KKT objective-gap estimate to
those exact coordinates of the manuscript's literal quadratic program. It
keeps the approximation tolerance explicit; the threshold search that
produces such a point is a separate runtime task.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- An exactly feasible point with a sufficiently small objective gap has
all row potentials and prices close to the selected rational KKT point. -/
theorem SpernerRationalQPKKT.xi_price_close {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hlam : 0 < lam) (η : ℚ) (hη : 0 < η)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η^2) :
    (∀ i : Fin n, |x.xi i - y.xi i| < η) ∧
      (∀ g : Fin m, |x.price g - y.price g| < η) := by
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
  have hsmallMatrix :
      spernerQPMatrixObjective lam x -
        spernerQPMatrixObjective lam y < lam * η^2 := by
    simpa only [spernerQPMatrixObjective_eq] using hsmall
  have hclose (col : SpernerQPVar n m)
      (hcurv : spernerQPQuadratic lam col = 2 * lam) :
      |spernerQPVarValue x col - spernerQPVarValue y col| < η := by
    have hpositive : 0 < spernerQPQuadratic lam col := by
      rw [hcurv]
      linarith
    have hsmallFinite :
        finiteDiagonalQuadraticObjective
            (spernerQPQuadratic lam) spernerQPLinear
            (spernerQPVarValue x) -
          finiteDiagonalQuadraticObjective
            (spernerQPQuadratic lam) spernerQPLinear
            (spernerQPVarValue y) <
          spernerQPQuadratic lam col * η^2 / 2 := by
      change spernerQPMatrixObjective lam x -
        spernerQPMatrixObjective lam y < _
      rw [hcurv]
      nlinarith [hsmallMatrix]
    exact finiteDiagonalQuadratic_kkt_coordinate_close
      (spernerQPQuadratic lam) spernerQPLinear
      (fun r : cert.active => spernerQPRowCoefficient r.1)
      (fun r : cert.active => (spernerQPRhs v rho M₀ r.1).eval w)
      (spernerQPVarValue y) (spernerQPVarValue x)
      (fun r : cert.active => cert.multiplier r.1)
      hQ hmu hstation hactive hfeasible
      col hpositive η hη hsmallFinite
  constructor
  · intro i
    simpa [spernerQPVarValue] using
      hclose (.xi i) (by simp [spernerQPQuadratic])
  · intro g
    simpa [spernerQPVarValue] using
      hclose (.price g) (by simp [spernerQPQuadratic])

end FairDivision.FE
