import FairDivision.Computation.Optimization.Convexity.RemainingCardSign

/-!
# Fairness comparison from exact primal-dual optimality

For a nonzero remainder, the price-extreme removals realize the common
interval endpoints. Assigned-edge tightness and dual feasibility give
the price gap; complementary-slackness row signs make its remaining
row-potential contribution nonpositive.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem weighted_fairnessResidual_le_priceEndpoint_gap
    {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A.1))
    (i j : Fin n) (hα : 0 ≤ α i) :
    α i * fairnessResidual hn hmn v A i j ≤
      priceLowerEndpoint (m / n) p (bundle A.1 j) -
        priceUpperEndpoint (m / n) (ξ i) p (bundle A.1 i) := by
  obtain ⟨c, g, hc, hg, hL, hU, hcnone⟩ :=
    exists_endpoint_removals_of_nonzero_remainder
      hn hmn hmod p ξ A i j
  have htight := (complementary_slackness v α ξ p A.1 A.2 hd heq).1 i
  have hsign := complementary_row_signs v α ξ p A.1 A.2 hd heq
  have hShortSign : (bundle A.1 i).card = m / n → ξ i ≤ 0 := by
    intro hcard
    exact hsign.1 i (by simp [rowExtra, hcard])
  have hLongSign : (bundle A.1 i).card = m / n + 1 → 0 ≤ ξ i := by
    intro hcard
    exact hsign.2 i (by simp [rowExtra, hcard])
  have hrow := remaining_card_row_charge_nonpos hmod A ξ i j c g
    hc hg hcnone hShortSign hLongSign
  have hgap := weightedResidual_le_remainingPriceGap
    hn hmn v α ξ p A i j c g hc hg hα hd htight
  rw [hL, hU] at hgap
  linarith

end FairDivision.Optimization
