import BalancedFairDivision.Addendum.SmallThreeRoundingMasks

/-! Positive partial overlap and the upper capacity of each position. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision.Topology.ConstrainedNecklace.Configuration
open HeterogeneousTwoAssembly FairDivision.Cake.NecklaceItemOverlaps SmallThreeGridModel
open SmallThreeRoundingWeights SmallThreeRoundingMasks

noncomputable def partialAllowed {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3) :
    Finset (Fin m) := (partialItems hm F).filter fun g => s ∈ allowedAt hm F g

theorem overlap_eq_zero_of_not_allowed {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (g : Fin m) (s : Fin 3) (hs : s ∉ allowedAt hm F g) : overlap (facePoint hm F) s g = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (overlap_nonneg _ _ _)
  exact fun h => hs ((mem_allowedAt_iff_pos hm F g s).2 h)

theorem overlap_lt_one_of_partial {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (g : Fin m) (s : Fin 3) (hg : g ∈ partialItems hm F) : overlap (facePoint hm F) s g < 1 := by
  classical
  have hcard : 1 < (allowedAt hm F g).card := by
    have htwo : 2 ≤ (allowedAt hm F g).card := by simpa [partialItems] using hg
    exact htwo
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨t, ht, hts⟩ : ∃ t ∈ allowedAt hm F g, t ≠ s := by
    by_cases h : a = s
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  have htPos := (mem_allowedAt_iff_pos hm F g t).1 ht
  have hSum := sum_overlap_column (facePoint_mem_slice hm F).1 g
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at hSum
  have hOther : overlap (facePoint hm F) t g ≤
      ∑ r ∈ Finset.univ.erase s, overlap (facePoint hm F) r g := by
    exact Finset.single_le_sum (fun r _ => overlap_nonneg _ r g)
      (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ _⟩)
  linarith

theorem sum_overlap_partialAllowed {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3) :
    (∑ g ∈ partialAllowed hm F s, overlap (facePoint hm F) s g) =
      ∑ g ∈ partialItems hm F, overlap (facePoint hm F) s g := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro g hg hn
  exact overlap_eq_zero_of_not_allowed hm F g s
    (fun hs => hn (Finset.mem_filter.mpr ⟨hg, hs⟩))

theorem partial_mass_positive {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3)
    (h : (partialAllowed hm F s).Nonempty) :
    0 < ∑ g ∈ partialItems hm F, overlap (facePoint hm F) s g := by
  rw [← sum_overlap_partialAllowed]
  apply Finset.sum_pos (s := partialAllowed hm F s) _ h
  intro g hg
  exact (mem_allowedAt_iff_pos hm F g s).1 (Finset.mem_filter.mp hg).2

theorem partial_mass_lt_capacity {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3)
    (h : (partialAllowed hm F s).Nonempty) :
    (∑ g ∈ partialItems hm F, overlap (facePoint hm F) s g) < (partialAllowed hm F s).card := by
  rw [← sum_overlap_partialAllowed]
  calc
    _ < ∑ _g ∈ partialAllowed hm F s, (1 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty h
      intro g hg
      exact overlap_lt_one_of_partial hm F g s (Finset.mem_filter.mp hg).1
    _ = _ := by simp

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
