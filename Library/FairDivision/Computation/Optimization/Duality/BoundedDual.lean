import FairDivision.Computation.Optimization.Prices.ExactPriceBounds
import FairDivision.Computation.Optimization.Convexity.NonexactPriceBounds

/-!
# Uniformly bounded exact balanced dual optima

Combining the exact and nonexact remainder cases gives a dual optimum inside
a box whose size depends only on a bound for weighted singleton values.
This is the compact domain needed for continuous regularization.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- For `m ≥ n > 0`, an integral primal optimum and a matching dual optimum
can be selected with `|ξ_i| ≤ 2V` and `|p_g| ≤ 3V`. -/
theorem exists_bounded_integral_dual_optimum {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (V : ℝ) (hV : ∀ i g, |α i * v i g| ≤ V) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∃ ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p =
          weightedWelfare v α (integralFractional A) ∧
        (∀ i, |ξ i| ≤ 2 * V) ∧
        ∀ g, |p g| ≤ 3 * V := by
  obtain ⟨A, hA, ξ, p, hd, heq, htight, hshort, hlong⟩ :=
    exists_integral_primal_dual_complementary hn v α
  by_cases hrem : m % n = 0
  · have hdiv : n ∣ m := Nat.dvd_of_mod_eq_zero hrem
    obtain ⟨ξ', p', hd', hobj, hξ', hp'⟩ :=
      exists_bounded_shift_of_exact hn hmn hdiv v α ξ p A hA hd
        htight hshort V hV
    exact ⟨A, hA, ξ', p', hd', hobj.trans heq, hξ', hp'⟩
  · have hpos : 0 < m % n := Nat.pos_of_ne_zero hrem
    exact ⟨A, hA, ξ, p, hd, heq,
      potential_abs_le_two_bound_of_remainder_pos hn hmn hpos v α ξ p A
        hA hd htight hshort hlong V hV,
      price_abs_le_three_bound_of_remainder_pos hn hmn hpos v α ξ p A
        hA hd htight hshort hlong V hV⟩

end FairDivision.Optimization
