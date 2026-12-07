import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPathDistinct
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPathSlack

/-!
# Total dual slack on the two expanded interpolation stages

Each stage is a segment of the injective reference-to-original path.
Consequently, its adjacent comparisons charge at most twice the global
nonnegative dual slack.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- First-stage adjacent slacks are bounded by twice the global slack. -/
theorem expandedPath_firstStage_slacks_le_total {n k T : ℕ}
    (s : Fin (expandedAgentCount n k T) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hT : 0 < T)
    (i : Fin n) (a : Fin k) :
    (∑ t ∈ Finset.range T,
      (s (expandedPathAgentNat n k T i a t) +
        s (expandedPathAgentNat n k T i a (t + 1)))) ≤
      2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  let path := expandedPathAgentNat n k T i a
  have hinjAll := expandedPathAgentNat_injOn n k T hT i a
  have hinj : Set.InjOn path (Finset.range (T + 1)) := by
    intro t ht s' hs' heq
    have ht' : t < T + 1 := Finset.mem_range.mp ht
    have hs'' : s' < T + 1 := Finset.mem_range.mp hs'
    apply hinjAll
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · exact heq
  exact adjacentSlack_sum_le_double_total s path hs hinj

/-- Second-stage adjacent slacks are bounded by twice the global slack. -/
theorem expandedPath_secondStage_slacks_le_total {n k T : ℕ}
    (s : Fin (expandedAgentCount n k T) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hT : 0 < T)
    (i : Fin n) (a : Fin k) :
    (∑ t ∈ Finset.range T,
      (s (expandedPathAgentNat n k T i a (T + t)) +
        s (expandedPathAgentNat n k T i a (T + t + 1)))) ≤
      2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  let path : ℕ → Fin (expandedAgentCount n k T) :=
    fun t => expandedPathAgentNat n k T i a (T + t)
  have hinjAll := expandedPathAgentNat_injOn n k T hT i a
  have hinj : Set.InjOn path (Finset.range (T + 1)) := by
    intro t ht s' hs' heq
    have ht' : t < T + 1 := Finset.mem_range.mp ht
    have hs'' : s' < T + 1 := Finset.mem_range.mp hs'
    have hleft : T + t ∈ Finset.range (2 * T + 1) := by
      exact Finset.mem_range.mpr (by omega)
    have hright : T + s' ∈ Finset.range (2 * T + 1) := by
      exact Finset.mem_range.mpr (by omega)
    have h := hinjAll hleft hright heq
    omega
  exact adjacentSlack_sum_le_double_total s path hs hinj

/-- The complete reference-to-original path charges each dual slack at
most twice, including the stage-junction agent. -/
theorem expandedPath_full_slacks_le_total {n k T : ℕ}
    (s : Fin (expandedAgentCount n k T) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hT : 0 < T)
    (i : Fin n) (a : Fin k) :
    (∑ t ∈ Finset.range (2 * T),
      (s (expandedPathAgentNat n k T i a t) +
        s (expandedPathAgentNat n k T i a (t + 1)))) ≤
      2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  exact adjacentSlack_sum_le_double_total s
    (expandedPathAgentNat n k T i a) hs
    (expandedPathAgentNat_injOn n k T hT i a)

end FairDivision.FE.Hardness
