import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthFinalWriter
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeFixedParameters
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZAllBooleanAnswerTransfer

/-!
# Section 4 final assignment word at the all-source answer interface

The dimension-carrying graph decoder and the fixed final writer have an
exact numeric tape handoff. The theorems here identify the Boolean word
that the writer returns on rejected and promised source circuits and
apply the fixed-accuracy Claim 3 theorem to every legal HZ answer.

This is a semantic and answer-side machine result. A finite product
machine that preserves the answer while running the total circuit graph
producer on an arbitrary source is still required for the full public
paired-input time bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthFinalSolution

open HZDimensionGraphLengthFinalWriter
open CircuitTotalGraphRAMExecution

/-- The concrete final writer's all-word Boolean answer function. -/
noncomputable def assignmentWord
    (source answerBits : List Bool) : List Bool :=
  CircuitAnswerCanonicalTM2.answerBits
    (allWordWriterJob claimThreeReleaseScale
      source answerBits)

/-- Rejected circuit words always produce the empty Boolean assignment,
independently of the HZ answer frame. -/
theorem assignmentWord_rejected
    (source answerBits : List Bool)
    (hgraph : totalGraphOutputWords source = []) :
    assignmentWord source answerBits = [] := by
  exact rejectedSource_finalWriter_empty claimThreeReleaseScale source answerBits hgraph

/-- Syntactically malformed circuit words are rejected by the total
source graph producer and therefore select the same empty assignment. -/
theorem assignmentWord_malformed
    (source answerBits : List Bool)
    (hdecode : decodePureCircuitWord source = none) :
    assignmentWord source answerBits = [] := by
  apply assignmentWord_rejected
  exact CircuitTotalGraphRAMExecution.totalGraphOutputWords_invalid
    source hdecode

/-- The physical answer writer agrees exactly with the manuscript's
Boolean answer map on every promised positive circuit and every HZ bit
word, including malformed HZ bit words. -/
theorem assignmentWord_promised
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answerBits : List Bool) :
    assignmentWord (pureCircuitBits C) answerBits =
      offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (pureCircuitBits C, answerBits) := by
  exact promisedPositive_finalWriter_output C hC hpositive answerBits

/-- Claim 3 closes the released FE Section 4 answer guarantee at the
actual all-word writer output. Only the final theorem statement needs
human inspection for the natural-language soundness claim. -/
theorem assignmentWord_solution
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answerBits : List Bool)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale (pureCircuitBits C))
      answerBits) :
    C.IsSolutionWord
      (assignmentWord (pureCircuitBits C) answerBits) := by
  rw [assignmentWord_promised C hC hpositive answerBits]
  exact offsetHZToPureCircuitAnswerWord_sound_fixedAccuracy
    C claimThreeReleaseScale hC hpositive
    claimThreeReleaseScale_referenceMultiplier
    answerBits haccepted

/-- The finite writer from the previous module receives exactly the
numeric output of the dimension-carrying graph/HZ decoder. This states
the whole second-to-third-stage tape identity with no promise. -/
theorem decoder_to_writer_tape
    (source answerBits : List Bool) :
    claimThreeReleaseScale.allWordDimensionAnswerWords
        source answerBits =
      CircuitAnswerCanonicalTM2.inputWords
        (allWordWriterJob claimThreeReleaseScale
          source answerBits) := by
  exact dimensionAnswerWords_eq_writerInput
    claimThreeReleaseScale source answerBits

end HZDimensionGraphLengthFinalSolution
end FairDivision.FE.Hardness
