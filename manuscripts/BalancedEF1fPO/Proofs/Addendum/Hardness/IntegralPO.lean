import BalancedEF1fPO.Proofs.Addendum.Hardness.IntegralPOComposition
import FairDivision.Markets.HyllandZeckhauser.Reduction.HardnessEndOfLineRestrictedHZPublicFP
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleSquarePromises
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicAnswerFP

/-! Addendum Theorem 6 for ordinary Pareto efficiency among balanced integral allocations. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Hardness

open FairDivision.FE.Hardness GameTheory.Complexity GameTheory.Complexity.Backend

namespace IntegralPO

/-- The actual canonical End-of-Line reduction for either sign. -/
noncomputable def reduction (chores : Bool) : SearchReduction endOfLineRelation
    (integralPORelation chores
      (expandedRationalInterpolation EndOfLineRestrictedHZPublicFP.targetError)
      (error EndOfLineRestrictedHZPublicFP.targetError)) := by
  have hζ : 0 < EndOfLineRestrictedHZPublicFP.targetError :=
    claimThreeReleaseScale.claimThreeTargetError_accuracy.1
  refine promisedReduction hζ chores EndOfLineRestrictedHZPublicFP.coreReduction
    EndOfLineRestrictedHZPublicFP.source_promise ?_
    (DivisiblePublicAnswerFP.answerBits hζ) (DivisiblePublicAnswerFP.answer_mem_FP hζ)
    (fun u hP x h => DivisiblePublicAnswerFP.every_robust_answer_sound hζ u hP x h)
  intro n u hP
  have hT := expandedRationalInterpolation_pos EndOfLineRestrictedHZPublicFP.targetError
  have hFair := DivisiblePublicRelations.fairnessError_pos hζ
  have hε : 0 ≤ error EndOfLineRestrictedHZPublicFP.targetError := by
    change 0 < DivisiblePublicRelations.envyError EndOfLineRestrictedHZPublicFP.targetError / 2 at hFair
    dsimp only [error]
    linarith
  have hAlphabet := DivisiblePublicRelations.table_promises EndOfLineRestrictedHZPublicFP.targetError u hP
  cases chores
  · exact ⟨hT, hε, hAlphabet.1⟩
  · exact ⟨hT, hε, hAlphabet.2⟩

end IntegralPO

/-- One absolute approximation factor and alphabet suffice for both strictly
positive and strictly negative instances with at most three values per row. -/
theorem integral_po_three_value_hardness :
    ∃ ε : ℝ, ∃ T : ℕ, 0 < ε ∧ 0 < T ∧
      PPADHard (integralPORelation false T ε) ∧
      PPADHard (integralPORelation true T ε) := by
  let ζ := EndOfLineRestrictedHZPublicFP.targetError
  have hζ : 0 < ζ := claimThreeReleaseScale.claimThreeTargetError_accuracy.1
  have hFair := DivisiblePublicRelations.fairnessError_pos hζ
  have hε : 0 < IntegralPO.error ζ := by
    change 0 < DivisiblePublicRelations.envyError ζ / 2 at hFair
    dsimp only [IntegralPO.error]
    linarith
  refine ⟨IntegralPO.error ζ, expandedRationalInterpolation ζ, hε,
    expandedRationalInterpolation_pos ζ, ?_, ?_⟩
  · intro R hR
    obtain ⟨upstream⟩ := endOfLineRelation_PPADHard R hR
    exact ⟨upstream.trans (IntegralPO.reduction false)⟩
  · intro R hR
    obtain ⟨upstream⟩ := endOfLineRelation_PPADHard R hR
    exact ⟨upstream.trans (IntegralPO.reduction true)⟩

end FairDivision.FE.MixedManna.Hardness
