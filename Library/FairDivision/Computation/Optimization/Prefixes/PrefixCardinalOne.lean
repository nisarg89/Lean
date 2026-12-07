import FairDivision.Computation.Optimization.Prefixes.PrefixCardinal

/-!
# The one-entry prefix of a nonnegative finite set
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A one-entry prefix maximum equals the maximum entry when scores
are nonnegative and the ground set is nonempty. -/
theorem finitePrefixBest_one_eq_sup
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x) :
    finitePrefixBest u X 1 = X.sup' hX u := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hSX : S ⊆ X ∧ S.card ≤ 1 := by
      simpa [finitePrefixCandidates] using hS
    by_cases hEmpty : S = ∅
    · simpa only [hEmpty, Finset.sum_empty] using
        (le_trans (hnonneg hX.choose hX.choose_spec)
          (Finset.le_sup' u hX.choose_spec))
    · have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hCard : S.card = 1 := by
        have hpos : 0 < S.card := Finset.card_pos.mpr hSnonempty
        omega
      obtain ⟨x,hSingle⟩ := Finset.card_eq_one.mp hCard
      have hx : x ∈ X := hSX.1 (by simp [hSingle])
      simp only [hSingle, Finset.sum_singleton]
      rw [Finset.le_sup'_iff]
      exact ⟨x,hx,le_rfl⟩
  · obtain ⟨x,hx,hval⟩ := Finset.exists_mem_eq_sup' hX u
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    refine ⟨{x}, ?_, ?_⟩
    · simp [finitePrefixCandidates, hx]
    · simpa [hval]

end FairDivision.Optimization
