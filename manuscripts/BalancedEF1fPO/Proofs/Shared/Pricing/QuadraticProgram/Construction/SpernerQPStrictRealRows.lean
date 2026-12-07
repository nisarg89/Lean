import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPStrictInterior
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPIntegerUpperRows

/-!
# Strict FE QP point in the ellipsoid's real upper-row form

The quarter-unit slack proved for the manuscript's rational lower-bound
inequalities is transported to the exact integer upper-bound matrix used
by the normalized rational ellipsoid search.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace FairDivision.FE

/-- Evaluating a real QP row on a cast rational point agrees with casting
the literal rational row value. -/
theorem spernerQPRealVectorRowValue_cast {n m : ℕ}
    (row : SpernerQPRow n m)
    (y : SpernerRationalQPPoint n m) :
    spernerQPRealVectorRowValue row
        (fun col => (spernerQPVarValue y col : ℝ)) =
      (spernerQPRowValue row y : ℝ) := by
  cases row <;>
    simp [spernerQPRealVectorRowValue,
      spernerQPVarValue, spernerQPRowValue]

/-- The concrete strict point has the same uniform row slack after exact
integer upper-row conversion and rational-to-real casting. -/
theorem spernerQPStrictPoint_real_upper_slack {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho : ℚ)
    (w : Fin n → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (row : SpernerQPRow n m) :
    (∑ col : SpernerQPVar n m,
      (spernerQPIntegerUpperMatrix row col : ℝ) *
        (spernerQPVarValue
          (spernerQPStrictPoint n m (4 * V + 1)) col : ℝ)) +
        (1 / 4 : ℝ) ≤
      (spernerQPIntegerUpperBound v rho (4 * V + 1) w row : ℝ) := by
  have hrat := spernerQPStrictPoint_row_slack
    v rho w V hV hweighted row
  have hreal :
      ((spernerQPRhs v rho (4 * V + 1) row).eval w : ℝ) +
          (1 / 4 : ℝ) ≤
        (spernerQPRowValue row
          (spernerQPStrictPoint n m (4 * V + 1)) : ℝ) := by
    have hcast :
        (((spernerQPRhs v rho (4 * V + 1) row).eval w +
            (1 / 4 : ℚ) : ℚ) : ℝ) ≤
          (spernerQPRowValue row
            (spernerQPStrictPoint n m (4 * V + 1)) : ℝ) := by
      exact_mod_cast hrat
    simpa using hcast
  rw [← spernerQPRealVectorRowValue_cast] at hreal
  rw [spernerQPIntegerUpperMatrix_real_row]
  dsimp [spernerQPIntegerUpperBound]
  simp only [Rat.cast_neg]
  linarith

end FairDivision.FE
