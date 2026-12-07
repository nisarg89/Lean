import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedHallCount
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyHallCapacityCore

/-!
# Population capacities for the source Hall inequality

On copies of a source-good set, any selected original-copy population
consumes at most its cardinality, and all interpolation agents consume
at most their cardinality. These are the two allowed-population terms
in the manuscript's `k|J| ≤ k|N(J)| + I + B` count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Restricting an expanded matching row to copies of a source-good
subset cannot exceed the row's unit supply. -/
theorem expandedOriginalGood_subset_row_le_one {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (J : Finset (Fin n))
    (a : Fin (expandedAgentCount n k T)) :
    (∑ g ∈ J, ∑ c : Fin k,
      x a (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) ≤ 1 := by
  exact CopyProjection.originalGood_subset_row_le_one (expandedGoodCode n k T d)
    (x a) (hx.1 a) (hx.2.1 a) J

/-- The original copies of agents in `N` consume at most `k|N|` mass
from the copies of any source-good set. -/
theorem expandedOriginalPopulation_mass_le {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (J N : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k,
      ∑ i ∈ N, ∑ a : Fin k,
        x (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) ≤
      ((N.card * k : ℕ) : ℝ) := by
  simpa only [Nat.cast_mul] using CopyProjection.population_mass_le
    (fun i a g c => x (expandedAgentCode n k T (.inl (.inl (i, a))))
      (expandedGoodCode n k T d (.inl (.inl (g, c))))) J N
    (fun i a => expandedOriginalGood_subset_row_le_one (d := d) x hx J _)

/-- All interpolation agents together consume at most their total
population `I=n(2T-1)` from copies of any source-good set. -/
theorem expandedInterpolationPopulation_mass_le {n k T d : ℕ}
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (J : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k,
      ∑ i : Fin n, ∑ t : Fin (2 * T - 1),
        x (expandedAgentCode n k T (Sum.inr (i, t)))
          (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c))))) ≤
      (interpolationCount n T : ℝ) := by
  simpa only [interpolationCount, Finset.card_univ, Fintype.card_fin, Nat.cast_mul] using
    CopyProjection.population_mass_le
      (fun i t g c => x (expandedAgentCode n k T (.inr (i, t)))
        (expandedGoodCode n k T d (.inl (.inl (g, c))))) J Finset.univ
      (fun i t => expandedOriginalGood_subset_row_le_one (d := d) x hx J _)

end FairDivision.FE.Hardness
