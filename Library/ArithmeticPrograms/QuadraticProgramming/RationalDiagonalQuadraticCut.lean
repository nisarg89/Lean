import Mathlib.Tactic

/-!
# Rational separation cut for a diagonal convex quadratic

The FE selected-price QP has a nonnegative diagonal quadratic term. A
violating rational point gives a rational separating hyperplane using its
exact gradient. This is the mathematical cut needed to reuse a generic
ellipsoid iteration for a quadratic threshold set; a costed separation
oracle and exact optimum recovery remain separate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Optimization

/-- Diagonal convex quadratic objective over rational coordinates. -/
def diagonalQuadraticObjective {d : ℕ}
    (q c x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, (q i * (x i)^2 + c i * x i)

/-- Exact rational gradient of a diagonal quadratic. -/
def diagonalQuadraticGradient {d : ℕ}
    (q c x : Fin d → ℚ) (i : Fin d) : ℚ :=
  2 * q i * x i + c i

/-- Convexity's first-order inequality, with no analytic limit argument. -/
theorem diagonalQuadratic_gradient_lower_bound {d : ℕ}
    (q c x y : Fin d → ℚ) (hq : ∀ i, 0 ≤ q i) :
    diagonalQuadraticObjective q c x +
      ∑ i : Fin d, diagonalQuadraticGradient q c x i * (y i - x i) ≤
        diagonalQuadraticObjective q c y := by
  change
    (∑ i : Fin d, (q i * (x i)^2 + c i * x i)) +
      (∑ i : Fin d, ((2 * q i * x i + c i) * (y i - x i))) ≤
        ∑ i : Fin d, (q i * (y i)^2 + c i * y i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hsquare : 0 ≤ q i * (y i - x i)^2 :=
    mul_nonneg (hq i) (sq_nonneg _)
  nlinarith

/-- If the query point violates a quadratic threshold, its gradient
strictly separates it from every point below the threshold. -/
theorem diagonalQuadratic_gradient_separates_sublevel {d : ℕ}
    (q c x y : Fin d → ℚ) (hq : ∀ i, 0 ≤ q i) (t : ℚ)
    (hx : t < diagonalQuadraticObjective q c x)
    (hy : diagonalQuadraticObjective q c y ≤ t) :
    (∑ i : Fin d, diagonalQuadraticGradient q c x i * y i) <
      ∑ i : Fin d, diagonalQuadraticGradient q c x i * x i := by
  have hfirst := diagonalQuadratic_gradient_lower_bound q c x y hq
  have hsplit :
      (∑ i : Fin d, diagonalQuadraticGradient q c x i * (y i - x i)) =
        (∑ i : Fin d, diagonalQuadraticGradient q c x i * y i) -
          ∑ i : Fin d, diagonalQuadraticGradient q c x i * x i := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit] at hfirst
  linarith

/-- A violated threshold with a feasible point has a nonzero gradient.
This supplies the nonzero cut-normal premise of rational ellipsoid geometry. -/
theorem diagonalQuadratic_gradient_ne_zero_of_sublevel {d : ℕ}
    (q c x y : Fin d → ℚ) (hq : ∀ i, 0 ≤ q i) (t : ℚ)
    (hx : t < diagonalQuadraticObjective q c x)
    (hy : diagonalQuadraticObjective q c y ≤ t) :
    ∃ i : Fin d, diagonalQuadraticGradient q c x i ≠ 0 := by
  have hcut :=
    diagonalQuadratic_gradient_separates_sublevel q c x y hq t hx hy
  by_contra h
  have hzero : ∀ i : Fin d, diagonalQuadraticGradient q c x i = 0 := by
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  simp [hzero] at hcut

end FairDivision.Optimization
