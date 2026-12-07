import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Defs

/-!
# Executable rational square-system candidate

Cramer's rule gives a total candidate vector using determinants and rational
division. Unlike Mathlib's general `Matrix.inv` instance, the formula is a
computable definition on a finite matrix. Its equality to any existing
solution when the determinant is nonzero is the completeness bridge for
enumerated column bases.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The total rational Cramer candidate; an invalid singular basis will be
rejected by the subsequent exact row and nonnegativity checks. -/
def rationalCramerCandidate {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℚ) (b : Fin r → ℚ) : Fin r → ℚ :=
  fun i => B.cramer b i / B.det

/-- On a nonsingular square system, the Cramer candidate recovers every
solution exactly. -/
theorem rationalCramerCandidate_eq_of_mulVec {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℚ) (b z : Fin r → ℚ)
    (hdet : B.det ≠ 0) (hz : B.mulVec z = b) :
    rationalCramerCandidate B b = z := by
  have hcramer : B.cramer b = B.det • z := by
    rw [← hz, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp only [rationalCramerCandidate, hcramer, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ (z i) hdet

end FairDivision.FE
