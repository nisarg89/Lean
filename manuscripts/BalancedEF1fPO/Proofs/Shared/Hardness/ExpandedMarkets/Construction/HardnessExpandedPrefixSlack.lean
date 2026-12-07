import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPathSlack

/-!
# Dual slack accounting on a partial interpolation path

A prefix of the complete path still visits each agent at most once.
The same applies to a prefix of the second stage. Both prefix sums are
therefore bounded by twice the global nonnegative slack.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Any prefix up to the original-copy endpoint charges each dual slack
at most twice. -/
theorem expandedPath_prefix_slacks_le_total {n k T : ℕ}
    (s : Fin (expandedAgentCount n k T) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hT : 0 < T)
    (i : Fin n) (a : Fin k) (m : ℕ) (hm : m ≤ 2 * T) :
    (∑ t ∈ Finset.range m,
      (s (expandedPathAgentNat n k T i a t) +
        s (expandedPathAgentNat n k T i a (t + 1)))) ≤
      2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  let path := expandedPathAgentNat n k T i a
  have hinjAll := expandedPathAgentNat_injOn n k T hT i a
  have hinj : Set.InjOn path (Finset.range (m + 1)) := by
    intro t ht t' ht' heq
    have ht'' : t < m + 1 := Finset.mem_range.mp ht
    have ht''' : t' < m + 1 := Finset.mem_range.mp ht'
    apply hinjAll
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · exact heq
  exact adjacentSlack_sum_le_double_total s path hs hinj

/-- The initial `m` edges of the second stage also charge each dual
slack at most twice. -/
theorem expandedPath_secondPrefix_slacks_le_total {n k T : ℕ}
    (s : Fin (expandedAgentCount n k T) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hT : 0 < T)
    (i : Fin n) (a : Fin k) (m : ℕ) (hm : m ≤ T) :
    (∑ t ∈ Finset.range m,
      (s (expandedPathAgentNat n k T i a (T + t)) +
        s (expandedPathAgentNat n k T i a (T + t + 1)))) ≤
      2 * (∑ j : Fin (expandedAgentCount n k T), s j) := by
  let path : ℕ → Fin (expandedAgentCount n k T) :=
    fun t => expandedPathAgentNat n k T i a (T + t)
  have hinjAll := expandedPathAgentNat_injOn n k T hT i a
  have hinj : Set.InjOn path (Finset.range (m + 1)) := by
    intro t ht t' ht' heq
    have ht'' : t < m + 1 := Finset.mem_range.mp ht
    have ht''' : t' < m + 1 := Finset.mem_range.mp ht'
    have hleft : T + t ∈ Finset.range (2 * T + 1) :=
      Finset.mem_range.mpr (by omega)
    have hright : T + t' ∈ Finset.range (2 * T + 1) :=
      Finset.mem_range.mpr (by omega)
    have h := hinjAll hleft hright heq
    omega
  exact adjacentSlack_sum_le_double_total s path hs hinj

end FairDivision.FE.Hardness
