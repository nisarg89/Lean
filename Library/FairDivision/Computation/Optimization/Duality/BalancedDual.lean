import FairDivision.Computation.Optimization.Convexity.Welfare

/-!
# The balanced assignment dual

This module records the finite primal--dual inequality used in Section 3 of
the mixed-manna manuscript. The dual has item prices and one row potential
per agent. The positive-part term accounts for the optional extra item in a
balanced bundle.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Feasibility of the price-potential dual for weighted values. -/
def DualFeasible {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ) : Prop :=
  ∀ i g, α i * v i g ≤ ξ i + p g

/-- The objective of the balanced assignment dual. -/
def balancedDualObjective {n m : ℕ} (ξ : Fin n → ℝ)
    (p : Fin m → ℝ) : ℝ :=
  (∑ g : Fin m, p g) +
    (∑ i : Fin n, (((m / n : ℕ) : ℝ) * ξ i + max (ξ i) 0))

/-- A row potential never contributes more than its balanced dual allowance. -/
theorem row_potential_le_dual {n m : ℕ} (ξ : ℝ)
    (R : ℝ) (hlo : ((m / n : ℕ) : ℝ) ≤ R)
    (hhi : R ≤ ((m / n : ℕ) : ℝ) + 1) :
    ξ * R ≤ ((m / n : ℕ) : ℝ) * ξ + max ξ 0 := by
  by_cases hξ : 0 ≤ ξ
  · rw [max_eq_left hξ]
    nlinarith [mul_nonneg hξ (sub_nonneg.mpr hhi)]
  · have hξ' : ξ ≤ 0 := le_of_lt (lt_of_not_ge hξ)
    rw [max_eq_right hξ']
    nlinarith [mul_nonneg (neg_nonneg.mpr hξ') (sub_nonneg.mpr hlo)]

/-- A feasible dual bounds the weighted welfare of every balanced fractional
allocation. No integrality or strong duality is needed for this direction. -/
theorem weightedWelfare_le_balancedDual {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x)
    (hd : DualFeasible v α ξ p) :
    weightedWelfare v α x ≤ balancedDualObjective ξ p := by
  have hterm (i : Fin n) (g : Fin m) :
      (α i * v i g) * x i g ≤ (ξ i + p g) * x i g :=
    mul_le_mul_of_nonneg_right (hd i g) (hx.1 i g)
  have hrow (i : Fin n) :
      ξ i * (∑ g : Fin m, x i g) ≤
        ((m / n : ℕ) : ℝ) * ξ i + max (ξ i) 0 :=
    row_potential_le_dual (ξ i) _ (hx.2.2 i).1 (hx.2.2 i).2
  calc
    weightedWelfare v α x =
        ∑ i : Fin n, ∑ g : Fin m, (α i * v i g) * x i g := by
      simp only [weightedWelfare, fractionalValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ ≤ ∑ i : Fin n, ∑ g : Fin m, (ξ i + p g) * x i g := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro g _
      exact hterm i g
    _ = (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) +
          ∑ g : Fin m, p g * (∑ i : Fin n, x i g) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
    _ = (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) +
          ∑ g : Fin m, p g := by simp only [hx.2.1, mul_one]
    _ ≤ balancedDualObjective ξ p := by
      unfold balancedDualObjective
      have hsum : (∑ i : Fin n, ξ i * (∑ g : Fin m, x i g)) ≤
          (∑ i : Fin n, (((m / n : ℕ) : ℝ) * ξ i + max (ξ i) 0)) := by
        apply Finset.sum_le_sum
        intro i _
        exact hrow i
      linarith

end FairDivision.Optimization
