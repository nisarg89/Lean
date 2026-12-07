import ArithmeticPrograms.QuadraticProgramming.DiagonalQPExplicitMarginParameters
import Mathlib.Data.Rat.Cast.Order

/-!
# Executable rational choices for QP margin parameters

The geometric ball proof uses real inequalities. The actual threshold search
must receive rational numbers whose binary encodings can be bounded. These
formulas make the same choices over rationals and prove that their real casts
are exactly the geometric parameters. The encoding-length estimate is
separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Rational move weight toward the strict FE QP point. -/
def diagonalQPMarginWeightQ (epsilon F : ℚ) : ℚ :=
  min 1 (epsilon / (4 * (F + 1)))

/-- Rational coordinate radius satisfying row and objective budgets. -/
def diagonalQPMarginRadiusQ (d : ℕ)
    (epsilon sigma F H B Q C : ℚ) : ℚ :=
  let θ := diagonalQPMarginWeightQ epsilon F
  let K := Q * (2 * B) + C
  min 1 (min (θ * sigma / (H + 1))
    (epsilon / (2 * ((d : ℚ) + 1) * (K + 1))))

/-- Casting the rational weight produces exactly the real geometric weight. -/
theorem diagonalQPMarginWeightQ_cast (epsilon F : ℚ) :
    (diagonalQPMarginWeightQ epsilon F : ℝ) =
      diagonalQPMarginWeight (epsilon : ℝ) (F : ℝ) := by
  simp [diagonalQPMarginWeightQ, diagonalQPMarginWeight]

/-- Casting the rational radius produces exactly the real geometric radius. -/
theorem diagonalQPMarginRadiusQ_cast (d : ℕ)
    (epsilon sigma F H B Q C : ℚ) :
    (diagonalQPMarginRadiusQ d epsilon sigma F H B Q C : ℝ) =
      diagonalQPMarginRadius d (epsilon : ℝ) (sigma : ℝ)
        (F : ℝ) (H : ℝ) (B : ℝ) (Q : ℝ) (C : ℝ) := by
  simp [diagonalQPMarginRadiusQ, diagonalQPMarginRadius,
    diagonalQPMarginWeightQ_cast]

end FairDivision.Optimization
