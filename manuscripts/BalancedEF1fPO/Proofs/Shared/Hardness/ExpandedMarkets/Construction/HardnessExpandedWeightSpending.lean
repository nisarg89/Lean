import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessMaxWeightPrice
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRevenue
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedDual

/-!
# Largest welfare weight versus largest spending

This is the remaining quantitative price step in the manuscript's
expanded matching market. It assumes the already isolated global utility
gap and small total dual slack; the restricted-HZ source classes must
supply the former in the final reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The actual expanded market satisfies
`δ θ αmax ≤ 6 bmax`, where `θ = 1/d`. -/
theorem expanded_maxWeight_spending_bound {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (hα : ∀ i, 0 ≤ α i)
    (hαsum : (∑ i, α i) = 1)
    (hp : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hsnonneg : ∀ i, 0 ≤ s i)
    (hcommon : ∀ g ∈ expandedUniversalSet n k T d,
      ∀ h ∈ expandedUniversalSet n k T d, p g = p h)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : ∀ i,
      crossValue (expandedSquareValueExplicit (d := d) u) x i i ≤ 1 - δ)
    (hS : (∑ i, s i) ≤ δ / (2 * (expandedAgentCount n k T : ℝ)))
    (g : Fin (universalGoodCount n k d))
    (bmax : ℝ) (hbmax : ∀ i, matchingSpending p x i ≤ bmax) :
    ∃ imax : Fin (expandedAgentCount n k T),
      (∀ i, α i ≤ α imax) ∧
      1 / (expandedAgentCount n k T : ℝ) ≤ α imax ∧
      δ * (1 / (d : ℝ)) * α imax ≤ 6 * bmax := by
  let ug := expandedGoodCode n k T d (Sum.inl (Sum.inr g))
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hgood : ∀ i : Fin (expandedAgentCount n k T),
      expandedSquareValueExplicit (n := n) (k := k) (T := T) (d := d) u i ug = 1 := by
    intro i
    exact expandedUniversal_value_one u i g
  obtain ⟨imax, himax, hrecip, hprice⟩ :=
    exists_maxWeight_universalPrice_half hA
      (expandedSquareValueExplicit (d := d) u) x α ξ p s
      hx hα hαsum hp hsupport hsnonneg δ hδ hgap hS ug hgood
  have hug : ug ∈ expandedUniversalSet n k T d := by
    unfold ug expandedUniversalSet
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
  have hsame : ∀ h ∈ expandedUniversalSet n k T d, p h = p ug := by
    intro h hh
    exact hcommon h hh ug hug
  have hrev := expandedUniversal_revenue_le_maxSpending hn hk hd hdiv hT
    x p hx hp (p ug) bmax hsame hbmax
  have hθ : 0 ≤ (1 / (d : ℝ)) := by positivity
  have hbound := maxWeight_spending_bound δ (1 / (d : ℝ))
    (α imax) (p ug) bmax hθ hprice hrev
  exact ⟨imax, himax, hrecip, hbound⟩

end FairDivision.FE.Hardness
