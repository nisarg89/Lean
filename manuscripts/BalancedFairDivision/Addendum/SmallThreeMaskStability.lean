import BalancedFairDivision.Addendum.SmallThreeRoundingWeights

/-! Four partial items exhaust the cut budget, fixing the rounding masks on larger faces. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeMaskStability

open SmallThreeGridModel SmallThreeRoundingWeights
open scoped BigOperators

theorem fourPartial_of_cutBounds {m : ℕ} (hm : 0 < m) {F G : GridFace m}
    (subset : F.val ⊆ G.val) (hfour : (partialItems hm F).card = 4)
    (nonempty : ∀ g, (allowedAt hm F g).Nonempty)
    (count : (partialItems hm G).card ≤ 4)
    (incidences : (∑ g ∈ partialItems hm G, (allowedAt hm G g).card) ≤
      (partialItems hm G).card + 4) : allowedAt hm F = allowedAt hm G := by
  let P := partialItems hm F
  let Q := partialItems hm G
  change P.card = 4 at hfour
  change Q.card ≤ 4 at count
  change (∑ g ∈ Q, (allowedAt hm G g).card) ≤ Q.card + 4 at incidences
  have partialMono : P ⊆ Q := by
    intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hg).2.trans
      (Finset.card_le_card (allowedAt_mono hm subset g))
  have same : P = Q := Finset.eq_of_subset_of_card_le partialMono (by omega)
  have cardQ : Q.card = 4 := same ▸ hfour
  have lower (g : Fin m) (hg : g ∈ Q) : 2 ≤ (allowedAt hm G g).card :=
    (Finset.mem_filter.mp hg).2
  have exactCount (g : Fin m) (hg : g ∈ Q) : (allowedAt hm G g).card = 2 := by
    by_contra different
    have larger : 2 < (allowedAt hm G g).card := lt_of_le_of_ne (lower g hg) (Ne.symm different)
    have more : (∑ _ ∈ Q, (2 : ℕ)) < ∑ j ∈ Q, (allowedAt hm G j).card :=
      Finset.sum_lt_sum lower ⟨g, hg, larger⟩
    simp only [Finset.sum_const, nsmul_eq_mul, cardQ] at more
    omega
  funext g
  refine Finset.eq_of_subset_of_card_le (allowedAt_mono hm subset g) ?_
  by_cases isPartial : g ∈ Q
  · have wasPartial : g ∈ P := by rwa [same]
    rw [exactCount g isPartial]
    exact (Finset.mem_filter.mp wasPartial).2
  · have fewer : ¬ 2 ≤ (allowedAt hm G g).card := fun two =>
      isPartial (Finset.mem_filter.mpr ⟨Finset.mem_univ _, two⟩)
    have positive := Finset.card_pos.mpr (nonempty g)
    omega


end FairDivision.BF.Addendum.SmallThreeMaskStability
