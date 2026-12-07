import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceRowMass
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyPriceCore

/-!
# Source-price cost of one interpolation bundle

An interpolation agent receives at most unit mass of copied original
goods. If every source cutoff price is at most `M`, this part of her
bundle costs at most `M`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One interpolation row contributes at most `M` to source-price
expenditure before averaging over the `k` original copies. -/
theorem expandedInterpolation_sourceCost_le {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (q : Fin n → ℝ) (M : ℝ)
    (hx : IsMatchingFractional x)
    (hqM : ∀ g, q g ≤ M) (hM : 0 ≤ M)
    (i : Fin n) (t : Fin (2 * T - 1)) :
    (∑ g : Fin n, ∑ c : Fin k,
      x (expandedAgentCode n k T (Sum.inr (i, t)))
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) *
        q g) ≤ M := by
  exact CopyProjection.originalCost_le_cap (expandedGoodCode n k T d)
    (x (expandedAgentCode n k T (.inr (i, t)))) q M
    (hx.1 _) (hx.2.1 _) hqM hM

end FairDivision.FE.Hardness
