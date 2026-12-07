import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZAllBooleanSourceAnswerRAM
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOffsetHZWordReduction
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# Exact public graph producer to HZ answer decoder handoff

The total source graph producer's selected numeric output is delimited
by its length before the HZ answer frame. The second-stage fixed TM2
consumes precisely those cells. On promised positive circuits its
numeric output is the manuscript's threshold answer word. Only the
final circuit assignment writer remains to consume that word with the
original source instance.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAllBooleanAnswerHandoff

open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZAllBooleanSourceAnswerRAM
open HZAllBooleanSourceAnswerTM2
open HZGraphWordPreprocessorRAM

/-- Packing the chosen graph output with the untouched framed answer
is exactly the all-word answer TM2's numeric input. -/
theorem producer_output_eq_answer_input
    (source answerBits : List Bool) :
    (totalGraphOutputWords source).length ::
      totalGraphOutputWords source ++
        (answerBits.length :: bitWords answerBits) =
      HZAllBooleanSourceAnswerTM2.inputWords
        ⟨source, answerBits⟩ := by
  rfl

/-- The outer length cell used by the compiled RAM wrapper has exactly
the handoff payload length. -/
theorem producer_output_eq_answer_physicalTape
    (source answerBits : List Bool) :
    let x := (totalGraphOutputWords source).length ::
      totalGraphOutputWords source ++
        (answerBits.length :: bitWords answerBits)
    x.length :: x =
      graphLengthPhysicalTape source answerBits := by
  rfl

/-- No source graph means a zero delimiter, so the subsequent answer
frame is never misread as a graph header. -/
theorem rejected_producer_output_eq_answer_default
    (source answerBits : List Bool)
    (hempty : totalGraphOutputWords source = []) :
    HZAllBooleanSourceAnswerTM2.inputWords
        ⟨source, answerBits⟩ =
      0 :: answerBits.length :: bitWords answerBits ∧
    HZAllBooleanSourceAnswerTM2.outputWords
        ⟨source, answerBits⟩ = [] := by
  constructor
  · exact graphLengthAnswerPayload_empty
      source answerBits hempty
  · simp [HZAllBooleanSourceAnswerTM2.outputWords,
      HZAllBooleanSourceAnswerRAM.sourceAnswerWords,
      hempty]

/-- A malformed source circuit takes the same default branch on every
proposed Boolean HZ answer. -/
theorem malformed_source_output_default
    (source answerBits : List Bool)
    (hbad : decodePureCircuitWord source = none) :
    HZAllBooleanSourceAnswerTM2.outputWords
      ⟨source, answerBits⟩ = [] := by
  exact (rejected_producer_output_eq_answer_default
    source answerBits
    (CircuitTotalGraphRAMExecution.totalGraphOutputWords_invalid
      source hbad)).2

/-- On canonical promised positive sources, the fixed graph-length
TM2 emits the exact threshold component of the released answer map. -/
theorem promised_positive_output
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answerBits : List Bool) :
    HZAllBooleanSourceAnswerTM2.outputWords
      ⟨pureCircuitBits C, answerBits⟩ =
      bitWords (offsetHZToThresholdAnswerWord
        claimThreeReleaseScale
        (thresholdGraphBits
          (thresholdGraphOfPureCircuit C),
          answerBits)) := by
  let G := thresholdGraphOfPureCircuit C
  have hgraph :=
    CircuitTotalGraphTM2.allWordGraphTM2_canonical_output C hC
  have hnonempty :
      totalGraphOutputWords (pureCircuitBits C) ≠ [] := by
    rw [hgraph]
    exact List.ne_nil_of_length_pos
      (HZGraphLengthGuardRAM.canonicalGraphWord_positive G)
  have hdecode := decodePureCircuitWord_roundtrip C
  have hG : G.IsAdmissible :=
    thresholdGraphOfPureCircuit_isAdmissible
      C hpositive hC
  simp [HZAllBooleanSourceAnswerTM2.outputWords,
    HZAllBooleanSourceAnswerRAM.sourceAnswerWords,
    hnonempty, hdecode, G,
    HZGuardedGraphBackendRAM.guardedThresholdAnswerWords,
    hG]

/-- On the same positive promised branch, the public HZ decoder's
output and the final circuit answer map use one identical threshold
word, even when the HZ answer bitstream is malformed. -/
theorem promised_positive_output_maps_to_circuit
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (answerBits : List Bool) :
    ∃ thresholdBits : List Bool,
      HZAllBooleanSourceAnswerTM2.outputWords
        ⟨pureCircuitBits C, answerBits⟩ =
        bitWords thresholdBits ∧
      offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (pureCircuitBits C, answerBits) =
      thresholdToPureCircuitAnswerWord
        (pureCircuitBits C, thresholdBits) := by
  refine ⟨offsetHZToThresholdAnswerWord
    claimThreeReleaseScale
    (thresholdGraphBits
      (thresholdGraphOfPureCircuit C), answerBits),
    promised_positive_output C hC hpositive answerBits, ?_⟩
  unfold offsetHZToPureCircuitAnswerWord
  rw [pureCircuitToThresholdWord_on_canonical C hC]

end HZAllBooleanAnswerHandoff
end FairDivision.FE.Hardness
