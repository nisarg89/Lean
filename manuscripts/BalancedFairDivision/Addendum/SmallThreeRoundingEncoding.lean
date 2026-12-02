import BalancedFairDivision.Addendum.SmallThreeEncodedQuotas
import BalancedFairDivision.Addendum.SmallThreeEncodingSimple
import BalancedFairDivision.Addendum.SmallThreeEncodingVertices

/-! Match each three-agent rounding face to the verified finite classifier. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision SmallAgentFlag SmallThreeGridModel SmallThreeRoundingWeights
open ThreeAgentRoundingClassification SmallThreeCutIncidence

/-- A face is a clique, or its exact adjacency is that of the classifier on its partial items. -/
theorem roundingFace_encoding {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    (∀ A B, RoundsFace hm F A → RoundsFace hm F B → OneClose A B) ∨
      ∃ (l : ℕ) (support : Support l) (quota : Quotas l) (lift : Assignment l ↪ Allocation 3 m),
        1 ≤ l ∧ l ≤ 4 ∧ admissible support quota = true ∧
        (∀ A, RoundsFace hm F A ↔ ∃ a ∈ vertices support quota, lift a = A) ∧
        (∀ a b, ThreeAgentRoundingClassification.oneClose a b = true ↔ OneClose (lift a) (lift b)) ∧
        (exceptional support quota = true → ExceptionalMask hm F) := by
  obtain ⟨hcover, hcard, _⟩ := roundingFace_cutBounds hm F
  by_cases hsimple : m % 3 = 0 ∧ (partialItems hm F).card ≤ 3
  · exact Or.inl (roundingFace_small_clique hm F hcover hsimple.1 hsimple.2)
  have hrow (s : Fin 3) : (partialAllowed hm F s).Nonempty := by
    by_cases hrem : m % 3 = 0
    · have hnot : ¬ (partialItems hm F).card ≤ 3 := fun h => hsimple ⟨hrem, h⟩
      have hfour : (partialItems hm F).card = 4 := by omega
      obtain ⟨g, hg, hs⟩ := roundingFace_allRows_partial hm F hfour s
      exact ⟨g, Finset.mem_filter.mpr ⟨hg, hs⟩⟩
    · exact partialAllowed_nonempty_of_residue hm F hcover hrem s
  have hCore := frozenCore_card_le hm F hcover
  obtain ⟨quota, hAdmissible, hQuota, hRho⟩ := exists_encoded_quotas hm F hcover hCore
    (fun s => residual_scaled_bounds hm F hcover s (hrow s))
  have hpos := ((admissible_iff _ _).1 hAdmissible).1.1
  refine Or.inr ⟨(partialItems hm F).card, encodeSupport hm F, quota, liftOwners hcover,
    hpos, hcard, hAdmissible, roundingFace_vertices hm F hcover quota hCore hQuota hRho,
    classifier_oneClose_lift hcover, ?_⟩
  intro hex
  obtain ⟨hfour, hzero, s, hs⟩ := exceptional_center (encodeSupport hm F) quota hex
  rw [encodedDegree_eq_capacity] at hs
  have hfull : partialAllowed hm F s = partialItems hm F :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  refine ⟨hfour, hRho.symm.trans hzero, s, ?_⟩
  intro g hg
  have hg' : g ∈ partialAllowed hm F s := hfull.symm ▸ hg
  change g ∈ (partialItems hm F).filter (fun j => s ∈ allowedAt hm F j) at hg'
  exact (Finset.mem_filter.mp hg').2

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
