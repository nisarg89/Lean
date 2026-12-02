import BalancedFairDivision.Addendum.SmallThreeRoundingMasks
import BalancedFairDivision.Addendum.SmallAgentFlag
import BalancedFairDivision.Addendum.ThreeAgentExceptionalCone

/-! Apply the checked finite square cone in the actual position labels. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeConeAdapter

open FairDivision SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingMasks

theorem cone_from_square_bundles {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (p : Equiv.Perm (Fin 3)) (data : ThreeAgentExceptionalCone.CorePartition m)
    (geometry : ThreeAgentExceptionalCone.IntervalAssumptions data)
    (squares : ∀ B : Allocation 3 m, RoundsFace hm F B →
      ∃ outer inner : Fin 2, ∀ s,
        bundle B (p s) = ThreeAgentExceptionalCone.place data
          (ThreeAgentExceptionalCone.squareOwner outer inner) s) :
    ∃ A : Allocation 3 m, IsBalanced A ∧ IsIntervalConnected 2 A ∧
      ∀ B, RoundsFace hm F B → SmallAgentFlag.OneClose A B := by
  open ThreeAgentExceptionalCone in
  obtain ⟨A₀,actual⟩ := place_complete data coneOwner
  let A : Allocation 3 m := p ∘ A₀
  have displayed (s : Fin 3) : bundle A (p s) =
      ThreeAgentExceptionalCone.place data ThreeAgentExceptionalCone.coneOwner s := by
    rw [← actual s]
    ext item
    simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, A, Function.comp_apply,
      p.injective.eq_iff]
  obtain ⟨⟨B,rounds⟩,_⟩ := roundingFace_geometry hm F
  obtain ⟨outer,inner,form⟩ := squares B rounds
  refine ⟨A, ?_,?_,?_⟩
  · intro s
    obtain ⟨q,rfl⟩ := p.surjective s
    have balance := rounds.1 (p q)
    rw [form q, ← ThreeAgentExceptionalCone.cone_preserves_bundle_cards data outer inner q,
      ← displayed q] at balance
    exact balance
  · intro s
    obtain ⟨q,rfl⟩ := p.surjective s
    rw [displayed]
    exact ThreeAgentExceptionalCone.cone_hasAtMostTwoIntervals data geometry q
  · intro C good s
    obtain ⟨q,rfl⟩ := p.surjective s
    obtain ⟨o,i,formC⟩ := squares C good
    have diff := ThreeAgentExceptionalCone.cone_bundles_exact_differences data o i q
    rw [displayed,formC]
    exact ⟨diff.2.le, diff.1.le⟩


end FairDivision.BF.Addendum.SmallThreeConeAdapter
