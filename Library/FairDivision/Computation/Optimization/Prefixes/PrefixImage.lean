import FairDivision.Computation.Optimization.Prefixes.PrefixEnvelope
import Mathlib.Data.Finset.Card

/-!
# Prefix maxima under an injective relabeling

The objective of a prefix maximum is unchanged when a finite set is
relabeled injectively. This lets item copies represent item bundles.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A prefix maximum is invariant under an injective relabeling of its
finite ground set. -/
theorem finitePrefixBest_image_of_injOn
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (u : β → ℝ) (S : Finset α)
    (hinj : Set.InjOn f S) (k : ℕ) :
    finitePrefixBest (u ∘ f) S k =
      finitePrefixBest u (S.image f) k := by
  classical
  have hforward : finitePrefixBest (u ∘ f) S k ≤
      finitePrefixBest u (S.image f) k := by
    obtain ⟨T, hT, hval⟩ :=
      Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty S k)
        (fun T => ∑ x ∈ T, (u ∘ f) x)
    have hTS : T ⊆ S ∧ T.card ≤ k := by
      simpa [finitePrefixCandidates] using hT
    have hTinj : Set.InjOn f T := hinj.mono hTS.1
    have hTi : T.image f ∈ finitePrefixCandidates (S.image f) k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.image_subset_image hTS.1
      · rw [(Finset.card_image_iff.mpr hTinj)]
        exact hTS.2
    change finitePrefixBest (u ∘ f) S k = ∑ x ∈ T, u (f x) at hval
    rw [hval, ← Finset.sum_image hTinj]
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨T.image f, hTi, le_rfl⟩
  have hback : finitePrefixBest u (S.image f) k ≤
      finitePrefixBest (u ∘ f) S k := by
    obtain ⟨R, hR, hval⟩ :=
      Finset.exists_mem_eq_sup' (finitePrefixCandidates_nonempty (S.image f) k)
        (fun R => ∑ y ∈ R, u y)
    have hRS : R ⊆ S.image f ∧ R.card ≤ k := by
      simpa [finitePrefixCandidates] using hR
    let T := S.filter (fun x => f x ∈ R)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hTi : T.image f = R := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hRS.1 hy)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    have hTinj : Set.InjOn f T := hinj.mono hTS
    have hTcard : T.card ≤ k := by
      calc
        T.card = (T.image f).card := (Finset.card_image_iff.mpr hTinj).symm
        _ = R.card := by rw [hTi]
        _ ≤ k := hRS.2
    have hTc : T ∈ finitePrefixCandidates S k :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hTcard⟩
    change finitePrefixBest u (S.image f) k = ∑ y ∈ R, u y at hval
    rw [hval, ← hTi, Finset.sum_image hTinj]
    unfold finitePrefixBest
    rw [Finset.le_sup'_iff]
    exact ⟨T, hTc, le_rfl⟩
  exact le_antisymm hforward hback

end FairDivision.Optimization
