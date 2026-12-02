import BalancedFairDivision.Addendum.SmallThreeRoundingAction

/-! The subcomplex on the rounding allocations of a grid face. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingBase

open FairDivision SmallAgentFlag SmallThreeGridModel SmallThreeRoundingWeights

/-- Retain the flag faces whose vertices round the same grid face. -/
def baseComplex {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    PreAbstractSimplicialComplex (Allocation 3 m) where
  faces := {S | S ∈ smallAllocationComplex 3 m ∧ ∀ A ∈ S, RoundsFace hm F A}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨((smallAllocationComplex 3 m).isRelLowerSet_faces hS.1).1, ?_⟩
    intro T hTS hT
    exact ⟨((smallAllocationComplex 3 m).isRelLowerSet_faces hS.1).2 hTS hT,
      fun A hA => hS.2 A (hTS hA)⟩

end FairDivision.BF.Addendum.SmallThreeRoundingBase
