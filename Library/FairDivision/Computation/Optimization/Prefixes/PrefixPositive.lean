import FairDivision.Computation.Optimization.Prefixes.PrefixImage

/-!
# Removing nonpositive elements from prefix maxima

Since a prefix maximum may choose fewer than its capacity, including a
nonpositive element can never improve its value.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem finitePrefixBest_mono_ground
    {α : Type*} [DecidableEq α] (u : α → ℝ)
    (X Y : Finset α) (hXY : X ⊆ Y) (k : ℕ) :
    finitePrefixBest u X k ≤ finitePrefixBest u Y k := by
  unfold finitePrefixBest
  apply Finset.sup'_le
  intro S hS
  rw [Finset.le_sup'_iff]
  have hS' : S ⊆ X ∧ S.card ≤ k := by
    simpa [finitePrefixCandidates] using hS
  have hSY : S ∈ finitePrefixCandidates Y k := by
    simp [finitePrefixCandidates, hS'.1.trans hXY, hS'.2]
  exact ⟨S, hSY, le_rfl⟩

/-- Only strictly positive entries can affect a prefix maximum. -/
theorem finitePrefixBest_eq_filter_pos
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest u X k =
      finitePrefixBest u (X.filter (fun x => 0 < u x)) k := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hSX : S ⊆ X ∧ S.card ≤ k := by
      simpa [finitePrefixCandidates] using hS
    let T := S.filter (fun x => 0 < u x)
    have hTsub : T ⊆ X.filter (fun x => 0 < u x) := by
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨hSX.1 (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hTcard : T.card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hSX.2
    have hTc : T ∈ finitePrefixCandidates
        (X.filter (fun x => 0 < u x)) k :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTcard⟩
    have hnonpos : (∑ x ∈ S.filter (fun x => ¬ 0 < u x), u x) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      exact le_of_not_gt (Finset.mem_filter.mp hx).2
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x => 0 < u x) u
    have hle : (∑ x ∈ S, u x) ≤ ∑ x ∈ T, u x := by
      dsimp [T]
      linarith
    rw [Finset.le_sup'_iff]
    exact ⟨T, hTc, hle⟩
  · exact finitePrefixBest_mono_ground u _ _ (Finset.filter_subset _ _) k

end FairDivision.Optimization
