import FairDivision.Computation.Optimization.Prefixes.PrefixPositive

/-!
# Clipping negative entries in a prefix maximum

A prefix may choose fewer than its capacity. Replacing every negative
entry by zero therefore leaves the maximum unchanged. This is useful
for price-profile identities at full bundle cardinality.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem finitePrefixBest_eq_clipped
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest u X k =
      finitePrefixBest (fun x => max (u x) 0) X k := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    rw [Finset.le_sup'_iff]
    refine ⟨S, hS, ?_⟩
    apply Finset.sum_le_sum
    intro x _
    exact le_max_left _ _
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hSX : S ⊆ X ∧ S.card ≤ k := by
      simpa [finitePrefixCandidates] using hS
    let T := S.filter (fun x => 0 < u x)
    have hTX : T ⊆ X :=
      (Finset.filter_subset _ _).trans hSX.1
    have hTcard : T.card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hSX.2
    have hTc : T ∈ finitePrefixCandidates X k :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTX, hTcard⟩
    have hzero :
        (∑ x ∈ S.filter (fun x => ¬ 0 < u x), max (u x) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact max_eq_right (le_of_not_gt (Finset.mem_filter.mp hx).2)
    have hpos : (∑ x ∈ T, max (u x) 0) = ∑ x ∈ T, u x := by
      apply Finset.sum_congr rfl
      intro x hx
      exact max_eq_left (le_of_lt (Finset.mem_filter.mp hx).2)
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => 0 < u x) (fun x => max (u x) 0)
    have hvalue : (∑ x ∈ S, max (u x) 0) = ∑ x ∈ T, u x := by
      dsimp [T] at hpos
      rw [hpos, hzero] at hsplit
      linarith
    rw [hvalue, Finset.le_sup'_iff]
    exact ⟨T, hTc, le_rfl⟩

end FairDivision.Optimization
