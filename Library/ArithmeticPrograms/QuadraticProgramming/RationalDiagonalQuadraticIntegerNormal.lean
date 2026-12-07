import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticCut
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Integer normal for a rational diagonal-quadratic cut

The public Lax ellipsoid geometry takes integer cut normals with squared
Euclidean norm at least one. Mathlib's `Matrix.den` and `Matrix.num` clear all
coordinates of a rational gradient using one positive denominator. This file
proves exact scaling and nontriviality; a runtime bit-length bound remains a
separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private def gradientRow {d : ℕ} (q c x : Fin d → ℚ) :
    Matrix (Fin 1) (Fin d) ℚ :=
  fun _ i => diagonalQuadraticGradient q c x i

/-- One positive common denominator for a rational QP gradient. -/
def diagonalQuadraticGradientDen {d : ℕ} (q c x : Fin d → ℚ) : ℕ :=
  (gradientRow q c x).den

/-- The exact gradient multiplied by the common denominator. -/
def diagonalQuadraticIntegerNormal {d : ℕ}
    (q c x : Fin d → ℚ) : Fin d → ℤ :=
  fun i => (gradientRow q c x).num 0 i

theorem diagonalQuadraticGradientDen_pos {d : ℕ}
    (q c x : Fin d → ℚ) :
    0 < diagonalQuadraticGradientDen q c x := by
  exact Nat.pos_of_ne_zero (Matrix.den_ne_zero (gradientRow q c x))

theorem diagonalQuadraticIntegerNormal_cast {d : ℕ}
    (q c x : Fin d → ℚ) (i : Fin d) :
    (diagonalQuadraticIntegerNormal q c x i : ℚ) =
      (diagonalQuadraticGradientDen q c x : ℚ) *
        diagonalQuadraticGradient q c x i := by
  let M := gradientRow q c x
  have hd : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  have hmul : (M.num 0 i : ℚ) = M 0 i * (M.den : ℚ) :=
    (div_eq_iff hd).mp (Matrix.num_div_den M 0 i)
  change (M.num 0 i : ℚ) = (M.den : ℚ) * M 0 i
  simpa only [mul_comm] using hmul

/-- If a quadratic threshold is violated while its sublevel set is
nonempty, the integer cut normal is nonzero. -/
theorem diagonalQuadraticIntegerNormal_ne_zero_of_sublevel {d : ℕ}
    (q c x y : Fin d → ℚ) (hq : ∀ i, 0 ≤ q i) (t : ℚ)
    (hx : t < diagonalQuadraticObjective q c x)
    (hy : diagonalQuadraticObjective q c y ≤ t) :
    diagonalQuadraticIntegerNormal q c x ≠ 0 := by
  obtain ⟨i, hi⟩ :=
    diagonalQuadratic_gradient_ne_zero_of_sublevel q c x y hq t hx hy
  intro hzero
  have hz : diagonalQuadraticIntegerNormal q c x i = 0 := by
    simpa using congrFun hzero i
  have hcast := diagonalQuadraticIntegerNormal_cast q c x i
  have hD : (diagonalQuadraticGradientDen q c x : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (diagonalQuadraticGradientDen_pos q c x))
  have hmul : (diagonalQuadraticGradientDen q c x : ℚ) *
      diagonalQuadraticGradient q c x i = 0 := by
    rw [← hcast, hz]
    norm_num
  exact hi ((mul_eq_zero.mp hmul).resolve_left hD)

end FairDivision.Optimization
