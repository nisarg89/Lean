import FairDivision.Computation.Optimization.Flow.IntegralOptimum
import FairDivision.Computation.Optimization.Duality.BalancedStrongDuality
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# Simultaneous integral primal and exact dual optima

The independently obtained integral and dual optima have the same value.
Consequently all assigned-edge and row slacks vanish. This is the starting
point for price normalization and the interlacing argument.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- An integral optimum and an exact price-potential dual optimum can be
chosen at the same weights. -/
theorem exists_integral_primal_dual_optimum {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∃ ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p =
          weightedWelfare v α (integralFractional A) := by
  obtain ⟨A, hA, hmaxA⟩ := exists_weighted_integral_max hn v α
  obtain ⟨x, hx, hmaxX, ξ, p, hd, hdual⟩ :=
    exists_balanced_dual_optimum hn v α
  have hAX : weightedWelfare v α (integralFractional A) ≤
      weightedWelfare v α x :=
    hmaxX _ (balanced_integral_fractional A hA)
  have hXA : weightedWelfare v α x ≤
      weightedWelfare v α (integralFractional A) := hmaxA x hx
  exact ⟨A, hA, ξ, p, hd, hdual.trans (le_antisymm hXA hAX)⟩

/-- The selected primal-dual pair has tight assigned edges and row signs. -/
theorem exists_integral_primal_dual_complementary {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∃ ξ : Fin n → ℝ, ∃ p : Fin m → ℝ,
        DualFeasible v α ξ p ∧
        balancedDualObjective ξ p =
          weightedWelfare v α (integralFractional A) ∧
        (∀ i : Fin n, ∀ g ∈ bundle A i,
          ξ i + p g = α i * v i g) ∧
        (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
        (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) := by
  obtain ⟨A, hA, ξ, p, hd, heq⟩ :=
    exists_integral_primal_dual_optimum hn v α
  have hedge := (complementary_slackness v α ξ p A hA hd heq).1
  have hsign := complementary_row_signs v α ξ p A hA hd heq
  refine ⟨A, hA, ξ, p, hd, heq, ?_, hsign.1, hsign.2⟩
  intro i g hg
  have h := hedge i g hg
  unfold edgeSlack at h
  linarith

end FairDivision.Optimization
