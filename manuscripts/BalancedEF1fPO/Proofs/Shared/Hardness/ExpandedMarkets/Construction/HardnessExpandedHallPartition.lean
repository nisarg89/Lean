import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallCapacity
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedForbiddenSource
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyHallPartitionCore

/-!
# Pointwise population partition on a positive-price copied good

For one copied good with positive source cutoff price, every unit of
consumption belongs to one of three accounts: original agents in a
chosen allowed-neighbor set, interpolation agents, or the expanded
forbidden-mass indicator. Reference agents always enter the third
account. This is the pointwise core of the manuscript's Hall count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open scoped Classical

/-- Every copied original-good column with positive source cutoff price
splits into allowed original-agent mass, interpolation mass, and mass
already counted by the expanded forbidden-assignment filter. -/
theorem expandedPositiveCopy_column_partition {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ h, 0 ≤ p h)
    (hu : ∀ i g, 0 ≤ u i g)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (N : Finset (Fin n)) (g : Fin n) (c : Fin k)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0)
    (hneighbor : ∀ i, 0 < u i g → i ∈ N) :
    (1 : ℝ) ≤
      (∑ i : Fin n, ∑ a : Fin k,
        if i ∈ N then
          x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
            (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) +
      (∑ i : Fin n, ∑ t : Fin (2 * T - 1),
        x (expandedAgentCode n k T (Sum.inr (i, t)))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) +
      (∑ a : Fin (expandedAgentCount n k T),
        if IsExpandedForbiddenAssignment (d := d) u p ρ a
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) then
          x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))
        else 0) := by
  classical
  apply CopyProjection.positiveCopy_column_partition (expandedAgentCode n k T)
    (fun a => x a (expandedGoodCode n k T d (.inl (.inl (g, c)))))
    (fun a => hx.1 _ _) (hx.2.2 _)
    (fun a => IsExpandedForbiddenAssignment (d := d) u p ρ a
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) N
  · intro i a hi
    have hZero : u i g = 0 :=
      le_antisymm (not_lt.mp (fun h => hi (hneighbor i h))) (hu i g)
    exact expandedOriginalSource_forbidden u p ρ hp hidentical c₀ i g a c hq hZero
  · intro i a
    exact expandedReferenceSource_forbidden u p ρ hp hidentical c₀ i g a c hq

end FairDivision.FE.Hardness
