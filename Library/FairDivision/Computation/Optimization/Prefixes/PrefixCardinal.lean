import FairDivision.Computation.Optimization.Prefixes.PrefixClip
import Mathlib.Data.Finset.Card

/-!
# Prefix maxima at full and penultimate cardinality

For nonnegative scores, a full-capacity prefix contains every entry.
A prefix one shorter omits an entry of minimum score.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem finitePrefixBest_eq_sum_of_card_le
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x)
    (k : ℕ) (hcard : X.card ≤ k) :
    finitePrefixBest u X k = ∑ x ∈ X, u x := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hSX : S ⊆ X := by
      exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    exact Finset.sum_le_sum_of_subset_of_nonneg hSX
      (fun x hxX _ => hnonneg x hxX)
  · unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    refine ⟨X, ?_, le_rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (by intro x hx; exact hx), hcard⟩

/-- A prefix with capacity one less than the set size omits its least
entry when all scores are nonnegative. -/
theorem finitePrefixBest_card_pred_eq_sum_sub_inf
    {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) (hX : X.Nonempty)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x) :
    finitePrefixBest u X (X.card - 1) =
      (∑ x ∈ X, u x) - X.inf' hX u := by
  classical
  apply le_antisymm
  · unfold finitePrefixBest
    apply Finset.sup'_le
    intro S hS
    have hSX : S ⊆ X ∧ S.card ≤ X.card - 1 := by
      simpa [finitePrefixCandidates] using hS
    have hlt : S.card < X.card := by
      have hpos : 0 < X.card := Finset.card_pos.mpr hX
      omega
    obtain ⟨x,hxDiff⟩ :=
      Finset.sdiff_nonempty_of_card_lt_card hlt
    have hxX : x ∈ X := (Finset.mem_sdiff.mp hxDiff).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hxDiff).2
    have hSErase : S ⊆ X.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr
        ⟨(fun h => hxS (h ▸ hy)), hSX.1 hy⟩
    have hsumS : (∑ y ∈ S, u y) ≤ ∑ y ∈ X.erase x, u y :=
      Finset.sum_le_sum_of_subset_of_nonneg hSErase
        (fun y hy _ => hnonneg y (Finset.mem_of_mem_erase hy))
    have hsumErase := Finset.sum_erase_add X u hxX
    have hInf : X.inf' hX u ≤ u x := Finset.inf'_le u hxX
    linarith
  · obtain ⟨x,hxX,hInf⟩ := Finset.exists_mem_eq_inf' hX u
    have hTc : X.erase x ∈ finitePrefixCandidates X (X.card - 1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.erase_subset _ _), ?_⟩
      rw [Finset.card_erase_of_mem hxX]
    have hsumErase := Finset.sum_erase_add X u hxX
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    refine ⟨X.erase x, hTc, ?_⟩
    rw [hInf]
    linarith

end FairDivision.Optimization
