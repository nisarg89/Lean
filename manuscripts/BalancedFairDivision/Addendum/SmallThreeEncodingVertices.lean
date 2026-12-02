import BalancedFairDivision.Addendum.SmallThreeRoundingSupport
import BalancedFairDivision.Addendum.SmallThreeEncodingArithmetic

/-! The classified words are exactly the balanced roundings of the face. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision SmallThreeGridModel SmallThreeRoundingWeights ThreeAgentRoundingClassification

/-- The only choices are a permitted owner and the residual quota for each partial item. -/
theorem lift_rounds_iff_classifier {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (quota : Quotas (partialItems hm F).card)
    (hCore : ∀ s, (frozenCore hcover s).card ≤ m / 3)
    (hQuota : ∀ s, (quota s).val = m / 3 - (frozenCore hcover s).card)
    (hRho : rho quota = m % 3) (a : Assignment (partialItems hm F).card) :
    RoundsFace hm F (liftOwners hcover a) ↔ a ∈ vertices (encodeSupport hm F) quota := by
  have hsize (s : Fin 3) :
      ((bundle (liftOwners hcover a) s).card = m / 3 ∨
        (bundle (liftOwners hcover a) s).card = upperSize 3 m) ↔
      ((quota s).val ≤ (Finset.univ.filter fun i => a i = s).card ∧
      (Finset.univ.filter fun i => a i = s).card ≤
        (quota s).val + (if rho quota = 0 then 0 else 1)) := by
    rw [lift_bundle_card, hQuota s, hRho]
    exact balanced_size_iff_residual_bounds (hCore s)
  rw [vertices_iff]
  constructor
  · intro h
    have allowed := (lift_allowed_iff hcover a).1 h.2
    exact ⟨fun i => (encodeSupport_iff hm F i (a i)).2 (allowed i),
      fun s => (hsize s).1 (h.1 s)⟩
  · rintro ⟨allowed, balanced⟩
    exact ⟨fun s => (hsize s).2 (balanced s),
      (lift_allowed_iff hcover a).2 fun i => (encodeSupport_iff hm F i (a i)).1 (allowed i)⟩

theorem roundingFace_vertices {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (quota : Quotas (partialItems hm F).card)
    (hCore : ∀ s, (frozenCore hcover s).card ≤ m / 3)
    (hQuota : ∀ s, (quota s).val = m / 3 - (frozenCore hcover s).card)
    (hRho : rho quota = m % 3) (A : Allocation 3 m) :
    RoundsFace hm F A ↔ ∃ a ∈ vertices (encodeSupport hm F) quota, liftOwners hcover a = A := by
  constructor
  · intro hA
    obtain ⟨a, rfl⟩ := rounds_lift_surjective hcover hA
    exact ⟨a, (lift_rounds_iff_classifier hm F hcover quota hCore hQuota hRho a).1 hA, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (lift_rounds_iff_classifier hm F hcover quota hCore hQuota hRho a).2 ha

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
