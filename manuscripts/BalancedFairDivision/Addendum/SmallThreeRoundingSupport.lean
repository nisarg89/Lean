import BalancedFairDivision.Addendum.SmallThreeRoundingReflect
import BalancedFairDivision.Addendum.SmallThreeWholePartial
import BalancedFairDivision.Addendum.SmallThreePartialOverlap

/-! Translate the actual support masks into the finite classifier's four codes. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open ThreeAgentRoundingClassification SmallThreeGridModel SmallThreeRoundingWeights

private theorem partial_code_exists {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (i : Fin (partialItems hm F).card) :
    ∃ code : Fin 4, ∀ s, allows code s = true ↔ s ∈ allowedAt hm F (partialEmbedding hm F i) := by
  apply exists_code_of_allowed
  have hmem := partialEmbedding_mem hm F i
  simpa only [partialItems, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

noncomputable def encodeSupport {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    Support (partialItems hm F).card := fun i => (partial_code_exists hm F i).choose

theorem encodeSupport_iff {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (i : Fin (partialItems hm F).card) (s : Fin 3) :
    allows (encodeSupport hm F i) s = true ↔ s ∈ allowedAt hm F (partialEmbedding hm F i) :=
  (partial_code_exists hm F i).choose_spec s

theorem encodedDegree_eq_capacity {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3) :
    degree (encodeSupport hm F) s = (partialAllowed hm F s).card := by
  classical
  rw [degree_eq_card]
  have heq : ((Finset.univ.filter fun i => allows (encodeSupport hm F i) s = true).map
      (partialEmbedding hm F)) = partialAllowed hm F s := by
    ext g
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, partialAllowed,
      encodeSupport_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨partialEmbedding_mem hm F i, hi⟩
    · rintro ⟨hg, hs⟩
      obtain ⟨i, rfl⟩ := exists_partialEmbedding hg
      exact ⟨i, hs, rfl⟩
  rw [← heq, Finset.card_map]

theorem sum_encodedDegree_eq_incidence {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    (∑ s, degree (encodeSupport hm F) s) =
      ∑ g ∈ partialItems hm F, (allowedAt hm F g).card := by
  classical
  simp only [encodedDegree_eq_capacity, partialAllowed, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_filter]
  simp

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
