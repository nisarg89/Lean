import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitMarketAllWordPublicTM2
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeMachineTimeBoundary
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordTransform

/-!
# Released fixed-scale FE market machine on all Boolean source words

The all-word finite TM2 has a total public Boolean input and output.
On the promised Pure-Circuit source language it produces exactly the
three-value rational HZ instance of the manuscript. The existing
all-answer soundness theorem therefore applies to its output.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ClaimThreePublicMarketMachine

open CircuitMarketAllWordPublicTM2

/-- One concrete finite TM2 at the manuscript's fixed rational scale. -/
noncomputable def machine :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool)
      (id : List Bool → List Bool)
      (CircuitMarketAllWordPublicTM2.marketBits
        claimThreeReleaseScale) :=
  CircuitMarketAllWordPublicTM2.publicBooleanMarketTM2
    claimThreeReleaseScale

/-- Its instance word is the manuscript's valuation table on every
promised positive source circuit. -/
theorem promised_instance_word
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4) :
    CircuitMarketAllWordPublicTM2.marketBits
        claimThreeReleaseScale
        (pureCircuitBits C) =
      FairDivision.FE.rationalInstanceBits
        (claimThreeReleaseScale.marketValueFinOffset
          (thresholdGraphOfPureCircuit C)
          (thresholdGraphOfPureCircuit_isAdmissible
            C hpositive hC)) := by
  rw [CircuitMarketAllWordPublicTM2.publicBooleanMarketTM2_promised_output
    claimThreeReleaseScale C hC hpositive]
  exact pureCircuitWordToOffsetHZMarketWord_on_canonical
    claimThreeReleaseScale C hC hpositive

/-- The exact output has the three-value HZ input promise used in the
FE hardness transfer. -/
theorem promised_source_promise
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4) :
    ∃ u : Fin
        (claimThreeReleaseScale.marketSize
          (thresholdGraphOfPureCircuit C)) →
        Fin
          (claimThreeReleaseScale.marketSize
            (thresholdGraphOfPureCircuit C)) → ℚ,
      CircuitMarketAllWordPublicTM2.marketBits
          claimThreeReleaseScale
          (pureCircuitBits C) =
        FairDivision.FE.rationalInstanceBits u ∧
      RestrictedHZThreeValuePromise u := by
  let G := thresholdGraphOfPureCircuit C
  let hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
  refine ⟨claimThreeReleaseScale.marketValueFinOffset
    G hG, ?_, ?_⟩
  · exact promised_instance_word C hC hpositive
  · exact claimThreeReleaseScale.marketValueFinOffset_sourcePromise
      G hG

/-- Every accepted HZ answer to the machine-produced instance maps to
a satisfying assignment of the promised source circuit. -/
theorem accepted_answer_sound
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answer : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (CircuitMarketAllWordPublicTM2.marketBits
        claimThreeReleaseScale
        (pureCircuitBits C)) answer) :
    C.IsSolutionWord
      (offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (pureCircuitBits C, answer)) := by
  rw [CircuitMarketAllWordPublicTM2.publicBooleanMarketTM2_promised_output
    claimThreeReleaseScale C hC hpositive] at haccepted
  exact fixedScaleHZWordReduction_sound
    C hC hpositive answer haccepted

end ClaimThreePublicMarketMachine
end FairDivision.FE.Hardness
