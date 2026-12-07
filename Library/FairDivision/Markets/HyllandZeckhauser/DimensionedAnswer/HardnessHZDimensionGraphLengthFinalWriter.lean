import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthAllWordInitial
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerPhysicalRAM
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitOffsetHZWordReduction

/-!
# Total all-Boolean assignment-writer job after HZ decoding

The dimension-carried decoder always emits a canonical numeric writer
request. A rejected source selects the empty `PureCircuit 0 0` job and
thus gives the empty public assignment. An accepted source selects its
parsed circuit and the guarded threshold answer. This is an exact
word-level handoff to the existing fixed finite writer, with no
unavailable computability premise inserted.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthFinalWriter

open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZAllBooleanSourceAnswerRAM
open HZDimensionGraphLengthAllWordSelector
open HZDimensionGraphLengthAllWordInitial
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM
open CircuitAnswerCanonicalTM2

/-- Canonical zero-wire circuit for the rejected-source writer branch. -/
def emptyCircuit : PureCircuit 0 0 :=
  ⟨Fin.elim0⟩

/-- A total Boolean threshold word selected from the guarded decoder. -/
noncomputable def selectedThresholdBits
    (s : ThresholdMarketScale)
    (source bits : List Bool) : List Bool :=
  if totalGraphOutputWords source = [] then []
  else
    match decodePureCircuitWord source with
    | some ⟨_, _, C⟩ =>
        let G := thresholdGraphOfPureCircuit C
        if G.IsAdmissible then
          offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)
        else []
    | none => []

/-- Numeric threshold output of the fixed graph-length decoder is
exactly the Boolean word selected above, on every source and answer. -/
theorem sourceAnswerWords_eq_selectedBits
    (s : ThresholdMarketScale)
    (source bits : List Bool) :
    s.sourceAnswerWords source bits =
      bitWords (selectedThresholdBits s source bits) := by
  classical
  unfold sourceAnswerWords selectedThresholdBits
  by_cases hempty : totalGraphOutputWords source = []
  · simp [hempty, bitWords]
  · cases hdecode : decodePureCircuitWord source with
    | none => simp [hempty, hdecode, bitWords]
    | some packed =>
        rcases packed with ⟨n, gates, C⟩
        by_cases hG :
            (thresholdGraphOfPureCircuit C).IsAdmissible
        · simp [hempty, hdecode, hG,
            guardedThresholdAnswerWords]
        · simp [hempty, hdecode, hG,
            guardedThresholdAnswerWords, bitWords]

/-- A source and HZ answer select one typed job for the existing
finite assignment writer. -/
noncomputable def allWordWriterJob
    (s : ThresholdMarketScale)
    (source bits : List Bool) :
    CircuitAnswerCanonicalTM2.Job :=
  if totalGraphOutputWords source = [] then
    { n := 0, gates := 0, circuit := emptyCircuit,
      bits := [] }
  else
    match decodePureCircuitWord source with
    | some ⟨n, gates, C⟩ =>
        { n := n, gates := gates, circuit := C,
          bits := selectedThresholdBits s source bits }
    | none =>
        { n := 0, gates := 0, circuit := emptyCircuit,
          bits := [] }

/-- The graph-length decoder's output is literally the final writer's
numeric input for all Boolean source and HZ answer words. -/
theorem dimensionAnswerWords_eq_writerInput
    (s : ThresholdMarketScale)
    (source bits : List Bool) :
    s.allWordDimensionAnswerWords source bits =
      CircuitAnswerCanonicalTM2.inputWords
        (allWordWriterJob s source bits) := by
  classical
  rw [allWordDimensionAnswerWords,
    sourceAnswerWords_eq_selectedBits]
  by_cases hempty : totalGraphOutputWords source = []
  · simp [allWordWriterJob, selectedDimensions,
      selectedThresholdBits, hempty,
      CircuitAnswerCanonicalTM2.inputWords,
      bitWords]
  · cases hdecode : decodePureCircuitWord source with
    | none =>
        simp [allWordWriterJob, selectedDimensions,
          selectedThresholdBits, hempty, hdecode,
          CircuitAnswerCanonicalTM2.inputWords,
          bitWords]
    | some packed =>
        rcases packed with ⟨n, gates, C⟩
        simp [allWordWriterJob, selectedDimensions,
          hempty, hdecode,
          CircuitAnswerCanonicalTM2.inputWords]

/-- The fixed final writer returns the empty assignment word on a
rejected source, after reading `0 :: 0 :: []`. -/
theorem rejectedSource_finalWriter_empty
    (s : ThresholdMarketScale)
    (source bits : List Bool)
    (hempty : totalGraphOutputWords source = []) :
    CircuitAnswerCanonicalTM2.answerBits
      (allWordWriterJob s source bits) = [] := by
  have hjob : allWordWriterJob s source bits =
      { n := 0, gates := 0, circuit := emptyCircuit,
        bits := [] } := by
    simp [allWordWriterJob, hempty]
  rw [hjob]
  simp only [CircuitAnswerCanonicalTM2.answerBits,
    thresholdToPureCircuitAnswerWord,
    decodePureCircuitWord_roundtrip]
  split <;> simp [pureAssignmentBits]

/-- The selected writer job agrees with the released manuscript answer
map on promised positive source circuits and arbitrary HZ answers. -/
theorem promisedPositive_finalWriter_output
    {n gates : ℕ}
    (C : PureCircuit n gates)
    (hC : C.WellFormed)
    (hpositive : 0 < n + gates * 4)
    (bits : List Bool) :
    CircuitAnswerCanonicalTM2.answerBits
      (allWordWriterJob claimThreeReleaseScale
        (pureCircuitBits C) bits) =
      offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale
        (pureCircuitBits C, bits) := by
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
  have hjob : allWordWriterJob claimThreeReleaseScale (pureCircuitBits C) bits =
      ⟨n, gates, C, offsetHZToThresholdAnswerWord claimThreeReleaseScale
        (thresholdGraphBits G, bits)⟩ := by
    rw [allWordWriterJob, ite_eq_right hnonempty, hdecode]
    simp [selectedThresholdBits, hnonempty, hdecode, hG, G]
  rw [hjob]
  simp [CircuitAnswerCanonicalTM2.answerBits, offsetHZToPureCircuitAnswerWord,
    pureCircuitToThresholdWord_on_canonical C hC, G]

end HZDimensionGraphLengthFinalWriter
end FairDivision.FE.Hardness
