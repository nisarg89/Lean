import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyPriceCore

/-!
# Cutoff-price cost of an original copied bundle

The source cutoff price on every copy is at most its expanded price.
Since all other expanded goods have nonnegative price and allocation,
the original-good part of an original copied agent's bundle costs no
more than her full expanded-market spending.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The original-good cutoff expenditure of one original-agent copy
is bounded by that agent's full expanded-market spending. -/
theorem expandedOriginalCopy_sourceCost_le_spending {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (c₀ : Fin k)
    (hp0 : ∀ h, 0 ≤ p h)
    (hx0 : ∀ a h, 0 ≤ x a h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (i : Fin n) (a : Fin k) :
    (∑ g : Fin n, ∑ c : Fin k,
      x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) *
      expandedSourceCutoffPrice (d := d) p ρ c₀ g) ≤
      matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) := by
  apply CopyProjection.originalCost_le_full (expandedGoodCode n k T d)
    (x (expandedAgentCode n k T (.inl (.inl (i, a))))) p
    (expandedSourceCutoffPrice (d := d) p ρ c₀) (hx0 _) hp0
  intro g c
  rw [expandedSourceCutoffPrice_eq_copy u p ρ hidentical c₀ g c]
  exact (priceAfterCutoff_bounds p ρ hp0 _).2

end FairDivision.FE.Hardness
