import FairDivision.Computation.Optimization.Prefixes.PrefixEnvelope
import FairDivision.Finite.ExactFairness.DescendingList
import FairDivision.Finite.ExactFairness.OrderedListSubset

/-!
# Finite prefix maxima as descending-list sums

For nonnegative scores, the maximum over all subbundles of size at
most `k` is attained by the first `k` entries of a descending list.
This bridges the continuous finite-max definition of a prefix to the
combinatorial price-pair proof.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The sorted-list realization of a finite prefix value. -/
theorem finitePrefixBest_eq_descending_sum
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x) :
    finitePrefixBest u X k =
      ∑ x ∈ ((descendingList u X).take k).toFinset, u x := by
  classical
  let l := descendingList u X
  let T := (l.take k).toFinset
  have horder : l.Pairwise (fun x y => u x ≥ u y) :=
    descendingList_pairwise u X
  have hl : l.Nodup := descendingList_nodup u X
  have hnonnegL : ∀ x ∈ l, 0 ≤ u x := by
    intro x hx
    exact hnonneg x ((mem_descendingList u X x).mp hx)
  have hTsub : T ⊆ X := by
    intro x hx
    have htake : x ∈ l.take k := by simpa [T] using hx
    exact (mem_descendingList u X x).mp (List.mem_of_mem_take htake)
  have hTcard : T.card ≤ k := by
    calc
      T.card ≤ (l.take k).length := List.toFinset_card_le (l.take k)
      _ ≤ k := List.length_take_le k l
  have hTcand : T ∈ finitePrefixCandidates X k := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hTsub, hTcard⟩
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hScand : S ⊆ X ∧ S.card ≤ k := by
      simpa [finitePrefixCandidates] using hS
    exact ordered_list_subset_sum_le_take_any l hl u horder
      hnonnegL S (fun x hx => (mem_descendingList u X x).mpr
        (hScand.1 hx)) k hScand.2
  · unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨T, hTcand, le_rfl⟩

end FairDivision.Optimization
