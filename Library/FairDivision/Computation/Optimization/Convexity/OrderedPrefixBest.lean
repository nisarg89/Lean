import FairDivision.Computation.Optimization.Convexity.SortedPrefixBest

/-!
# Prefix maxima for any descending enumeration

The sorted-list prefix formula does not depend on the particular tie
order chosen by insertion sort. Any nodup descending list enumerating
the same finite set gives the same finite prefix maximum.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A finite prefix maximum equals the first-`k` score sum of any
nonnegative descending nodup enumeration of its candidate set. -/
theorem finitePrefixBest_eq_ordered_list_sum
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (l : List α) (hl : l.Nodup)
    (horder : l.Pairwise (fun x y => u x ≥ u y))
    (hnonneg : ∀ x ∈ l, 0 ≤ u x)
    (k : ℕ) :
    finitePrefixBest u l.toFinset k =
      ∑ x ∈ (l.take k).toFinset, u x := by
  classical
  let T := (l.take k).toFinset
  have hTsub : T ⊆ l.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr
      (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hTcard : T.card ≤ k := by
    calc
      T.card ≤ (l.take k).length := List.toFinset_card_le (l.take k)
      _ ≤ k := List.length_take_le k l
  have hTcand : T ∈ finitePrefixCandidates l.toFinset k := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hTsub, hTcard⟩
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hScand : S ⊆ l.toFinset ∧ S.card ≤ k := by
      simpa [finitePrefixCandidates] using hS
    exact ordered_list_subset_sum_le_take_any l hl u horder
      hnonneg S (fun x hx => List.mem_toFinset.mp (hScand.1 hx))
      k hScand.2
  · unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨T, hTcand, le_rfl⟩

end FairDivision.Optimization
