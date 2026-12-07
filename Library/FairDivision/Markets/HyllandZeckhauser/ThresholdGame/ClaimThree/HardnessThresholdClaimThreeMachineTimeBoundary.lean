import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairData
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeFixedParameters
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSearchReduction

/-!
# Exact machine-time obligations for the fixed-scale FE reduction

The released FE hardness theorem must provide `FP` for the market
instance word and `FPn` for the joint source-instance/HZ-answer decoder.
The total word functions and their exact canonical soundness are already
named. This module fixes one unambiguous paired-input encoding and
states the two currently uninhabited Mathlib TM2 polynomial-time
certificates. The local IMP+ costed programs do not automatically
inhabit these TM2 or GameTheory complexity predicates.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact missing Mathlib TM2 certificate for the fixed-scale market
instance word function. No inhabitant is asserted here. -/
abbrev FixedScaleHZInstanceTM2Polytime :=
  Turing.TM2ComputableInPolyTime
    (id : List Bool → List Bool)
    (id : List Bool → List Bool)
    (pureCircuitWordToOffsetHZMarketWord
      claimThreeReleaseScale)

/-- Exact missing Mathlib TM2 certificate for the total two-input
answer decoder, with the framed pair format above. No inhabitant is
asserted here. -/
abbrev FixedScaleHZAnswerTM2Polytime :=
  Turing.TM2ComputableInPolyTime
    offsetHZAnswerPairBits
    (id : List Bool → List Bool)
    (offsetHZToPureCircuitAnswerWord
      claimThreeReleaseScale)

/-- The two distinct uniform-machine obligations that must eventually
be mapped into the pinned GameTheory `FP` and `FPn` fields. -/
structure FixedScaleHZWordRuntime where
  instanceTM2 : FixedScaleHZInstanceTM2Polytime
  answerTM2 : FixedScaleHZAnswerTM2Polytime

/-- The mathematical all-answer soundness field needed by the eventual
`SearchReduction` constructor is already unconditional on canonical
well-formed source circuits. -/
theorem fixedScaleHZWordReduction_sound
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answer : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale (pureCircuitBits C)) answer) :
    C.IsSolutionWord
      (offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (pureCircuitBits C, answer)) := by
  exact offsetHZToPureCircuitAnswerWord_sound_fixedAccuracy
    C claimThreeReleaseScale hC hpositive
    claimThreeReleaseScale_referenceMultiplier
    answer haccepted

end FairDivision.FE.Hardness
