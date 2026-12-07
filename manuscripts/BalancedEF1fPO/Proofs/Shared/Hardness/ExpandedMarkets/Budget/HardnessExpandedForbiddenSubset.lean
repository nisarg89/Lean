import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallAggregate
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyHallAccountsCore

/-!
# Restricting expanded forbidden mass to copied source goods

This is the subset step in the manuscript's Hall count: every
forbidden assignment charged on copied goods in `J` is already counted
in the global expanded forbidden mass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- The forbidden account on any subset of copied source-good columns
is bounded by the global forbidden-assignment mass. -/
theorem expandedForbiddenCopiedSubset_le {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (J : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k,
      ∑ a : Fin (expandedAgentCount n k T),
        if IsExpandedForbiddenAssignment (d := d) u p ρ a
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
          x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) ≤ expandedForbiddenMass (d := d) u x p ρ := by
  classical
  apply CopyProjection.copiedSubset_total_le (expandedGoodCode n k T d)
    (fun a g => if IsExpandedForbiddenAssignment (d := d) u p ρ a g then x a g else 0) _ J
  intro a g
  split_ifs
  · exact hx.1 a g
  · exact le_rfl

end FairDivision.FE.Hardness
