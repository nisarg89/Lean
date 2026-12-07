import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellField
import Mathlib.Tactic

/-!
# Exact rational orthogonal projection onto a routed segment line

The parameter is a dot product divided by the nonzero rational squared
length. Its projection normal is exactly orthogonal to the segment tangent.
This supplies the concrete normal required by the three-shell field. The
unclamped line parameter is intentional: this profile is used away from
segment endpoints, while corner cuts and genuine endpoints are handled by
their own local formulas.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace OrthogonalProjection

open ThreeShellField
open scoped BigOperators

def difference {D : ℕ} (start finish : Fin D → ℚ) : Fin D → ℚ := fun i => finish i - start i

def lineParameter {D : ℕ} (start finish x : Fin D → ℚ) : ℚ :=
  dot (difference start finish) (difference start x) / squareNorm (difference start finish)

def point {D : ℕ} (start finish : Fin D → ℚ) (t : ℚ) : Fin D → ℚ :=
  fun i => start i + t * difference start finish i

def projection {D : ℕ} (start finish x : Fin D → ℚ) : Fin D → ℚ :=
  point start finish (lineParameter start finish x)

def normal {D : ℕ} (start finish x : Fin D → ℚ) : Fin D → ℚ :=
  difference x (projection start finish x)

theorem dot_self {D : ℕ} (v : Fin D → ℚ) : dot v v = squareNorm v := by
  simp only [dot, squareNorm, pow_two]

theorem dot_difference_right {D : ℕ} (v a b : Fin D → ℚ) :
    dot v (difference a b) = dot v b - dot v a := by
  simp only [dot, difference, mul_sub, Finset.sum_sub_distrib]

/-- Squared length is positive for distinct finite rational endpoints. -/
theorem squareNorm_difference_pos {D : ℕ} (start finish : Fin D → ℚ)
    (hne : start ≠ finish) : 0 < squareNorm (difference start finish) := by
  have hCoord : ∃ i, start i ≠ finish i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hCoord
  have hDifference : difference start finish i ≠ 0 := by
    dsimp [difference]
    exact sub_ne_zero.mpr (Ne.symm hi)
  exact (sq_pos_of_ne_zero hDifference).trans_le (coordinate_square_le _ i)

/-- Dotting a point of the line against its tangent is affine in the
exact rational line parameter. -/
theorem dot_point_difference {D : ℕ} (start finish x : Fin D → ℚ) (t : ℚ) :
    dot (difference start finish) (difference x (point start finish t)) =
      t * squareNorm (difference start finish) -
        dot (difference start finish) (difference start x) := by
  unfold dot squareNorm difference point
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [difference]
  ring

/-- The actual projection normal is perpendicular to the tangent. -/
theorem normal_orthogonal {D : ℕ} (start finish x : Fin D → ℚ) (hne : start ≠ finish) :
    dot (difference start finish) (normal start finish x) = 0 := by
  have hNorm : squareNorm (difference start finish) ≠ 0 :=
    ne_of_gt (squareNorm_difference_pos start finish hne)
  rw [normal, projection, dot_point_difference, lineParameter, div_mul_cancel₀ _ hNorm, sub_self]

@[simp] theorem parameter_at_point {D : ℕ} (start finish : Fin D → ℚ)
    (hne : start ≠ finish) (t : ℚ) :
    lineParameter start finish (point start finish t) = t := by
  have hNorm : squareNorm (difference start finish) ≠ 0 :=
    ne_of_gt (squareNorm_difference_pos start finish hne)
  have hDot : dot (difference start finish) (difference start (point start finish t)) =
      t * squareNorm (difference start finish) := by
    simpa [difference, dot] using dot_point_difference start finish start t
  rw [lineParameter, hDot, mul_div_cancel_right₀ _ hNorm]

@[simp] theorem projection_at_point {D : ℕ} (start finish : Fin D → ℚ)
    (hne : start ≠ finish) (t : ℚ) :
    projection start finish (point start finish t) = point start finish t := by
  simp only [projection, parameter_at_point start finish hne t]

@[simp] theorem normal_at_point {D : ℕ} (start finish : Fin D → ℚ)
    (hne : start ≠ finish) (t : ℚ) : normal start finish (point start finish t) = fun _ => 0 := by
  funext i
  simp [normal, projection_at_point start finish hne t, difference]

/-- Orthogonal projection onto the line exactly minimizes squared distance:
any other line point adds a nonnegative tangent-square term. -/
theorem pythagorean {D : ℕ} (start finish x : Fin D → ℚ) (hne : start ≠ finish) (t : ℚ) :
    squareNorm (difference x (point start finish t)) =
      squareNorm (normal start finish x) +
        (t - lineParameter start finish x) ^ 2 * squareNorm (difference start finish) := by
  have hVector : difference x (point start finish t) =
      blend 1 (normal start finish x) (t - lineParameter start finish x) (difference start finish) := by
    funext i
    dsimp [difference, point, normal, projection, blend]
    ring
  have hOrth : dot (normal start finish x) (difference start finish) = 0 := by
    rw [dot_comm]
    exact normal_orthogonal start finish x hne
  rw [hVector, squareNorm_blend, hOrth]
  ring

theorem projection_minimizes_squareNorm {D : ℕ} (start finish x : Fin D → ℚ)
    (hne : start ≠ finish) (t : ℚ) :
    squareNorm (normal start finish x) ≤ squareNorm (difference x (point start finish t)) := by
  rw [pythagorean start finish x hne t]
  have hNonnegative := mul_nonneg (sq_nonneg (t - lineParameter start finish x))
    (squareNorm_nonnegative (difference start finish))
  linarith

end OrthogonalProjection
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
