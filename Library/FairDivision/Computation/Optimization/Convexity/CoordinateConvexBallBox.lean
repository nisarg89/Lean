import Mathlib.Tactic

/-!
# Coordinate bounds around a convex interpolation

A coordinate box is convex. A point within coordinate distance at most one
of an interpolation stays in the box enlarged by one. This small real
inequality packages the final box hypotheses of the diagonal-QP threshold
ball argument.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Every coordinate of a convex interpolation remains in the original box. -/
theorem coordinate_convex_combination_abs_le {d : ℕ}
    (x z : Fin d → ℝ) (θ B : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hx : ∀ i, |x i| ≤ B) (hz : ∀ i, |z i| ≤ B)
    (i : Fin d) :
    |(1 - θ) * x i + θ * z i| ≤ B := by
  have hweight : 0 ≤ 1 - θ := by linarith
  calc
    |(1 - θ) * x i + θ * z i| ≤
        |(1 - θ) * x i| + |θ * z i| := abs_add_le _ _
    _ = (1 - θ) * |x i| + θ * |z i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hweight,
        abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * B + θ * B := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hx i) hweight)
        (mul_le_mul_of_nonneg_left (hz i) hθ0)
    _ = B := by ring

/-- A coordinate perturbation of at most one enlarges the box by at most
one, independently of the number of coordinates. -/
theorem coordinate_near_convex_combination_abs_le {d : ℕ}
    (x z y : Fin d → ℝ) (θ δ B : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hδ1 : δ ≤ 1)
    (hx : ∀ i, |x i| ≤ B) (hz : ∀ i, |z i| ≤ B)
    (hdist : ∀ i, |y i - ((1 - θ) * x i + θ * z i)| ≤ δ)
    (i : Fin d) :
    |y i| ≤ B + 1 := by
  have hcenter := coordinate_convex_combination_abs_le
    x z θ B hθ0 hθ1 hB hx hz i
  have htriangle := abs_add_le
    (y i - ((1 - θ) * x i + θ * z i))
    ((1 - θ) * x i + θ * z i)
  have hrewrite :
      y i - ((1 - θ) * x i + θ * z i) +
          ((1 - θ) * x i + θ * z i) = y i := by ring
  rw [hrewrite] at htriangle
  linarith [hdist i]

end FairDivision.Optimization
