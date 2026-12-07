import FairDivision.Computation.Optimization.Duality.BoundedDual

/-!
# A weight-independent bound for singleton values

Weights in the unit simplex scale each item value by a number in `[0,1]`.
The finite sum of absolute item values bounds all such weighted values,
so one dual box works for every weight vector.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A simple common bound for the absolute singleton values. -/
def valueL1Bound {n m : ℕ} (v : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ g : Fin m, |v i g|

theorem valueL1Bound_nonneg {n m : ℕ}
    (v : Fin n → Fin m → ℝ) : 0 ≤ valueL1Bound v := by
  unfold valueL1Bound
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg (fun g _ => abs_nonneg _)

/-- Every unit-bounded nonnegative weight scales a singleton value by at
most the common value bound. -/
theorem weighted_value_abs_le_valueL1Bound {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    (i : Fin n) (g : Fin m) :
    |α i * v i g| ≤ valueL1Bound v := by
  have hscale : α i * |v i g| ≤ |v i g| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hα i).2)
      (abs_nonneg (v i g))]
  have hrow : |v i g| ≤ ∑ h : Fin m, |v i h| :=
    Finset.single_le_sum (fun h _ => abs_nonneg (v i h))
      (Finset.mem_univ g)
  have htotal : (∑ h : Fin m, |v i h|) ≤ valueL1Bound v := by
    unfold valueL1Bound
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun h _ => abs_nonneg (v j h)))
      (Finset.mem_univ i)
  rw [abs_mul, abs_of_nonneg (hα i).1]
  linarith

/-- For every unit-bounded nonnegative weight vector, an exact optimal
dual lies in one box determined only by the valuation table. -/
theorem exists_uniform_bounded_dual_optimum {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∃ ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p =
          weightedWelfare v α (integralFractional A) ∧
        (∀ i, |ξ i| ≤ 2 * valueL1Bound v) ∧
        ∀ g, |p g| ≤ 3 * valueL1Bound v := by
  exact exists_bounded_integral_dual_optimum hn hmn v α
    (valueL1Bound v) (weighted_value_abs_le_valueL1Bound v α hα)

end FairDivision.Optimization
