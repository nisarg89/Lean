import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthFinalSolution
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZCircuitAnswerBooleanOutputTM2
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition

/-!
# All-word graph/HZ decoder through the final assignment writer

Both stages are fixed finite machines. The decoder starts on the exact
numeric dimension, graph-length, graph, and HZ-answer payload selected
by the total source graph producer. Its output is cell-for-cell the
input of the fixed Pure-Circuit assignment writer. The remaining public
paired-input obligation is a finite product machine that preserves the
HZ answer while computing that source graph payload.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthSharpFinalTM2

open Lax759944.BinaryWordEncoding
open HZDimensionGraphLengthSharpTM2
open HZDimensionGraphLengthFinalWriter
open HZDimensionGraphLengthFinalSolution

/-- The final writer's selected job for an arbitrary Boolean source and
proposed HZ answer. -/
noncomputable def writerJob
    (j : HZDimensionGraphLengthSharpTM2.Job) :
    CircuitAnswerCanonicalTM2.Job :=
  allWordWriterJob claimThreeReleaseScale
    j.sourceBits j.answerBits

/-- The two concrete finite machines have one identical intermediate
numeric-symbol tape on every Boolean source and HZ answer. -/
theorem decoder_output_eq_writer_input
    (j : HZDimensionGraphLengthSharpTM2.Job) :
    HZDimensionGraphLengthSharpTM2.outputWords j =
      CircuitAnswerCanonicalTM2.inputWords
        (writerJob j) := by
  exact HZDimensionGraphLengthFinalWriter.dimensionAnswerWords_eq_writerInput
    claimThreeReleaseScale j.sourceBits j.answerBits

/-- Reindex the all-word decoder's compiled finite machine by the
actual assignment writer request, with no semantic computation in the
reindexing. -/
noncomputable def decoderAsWriterJobFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (fun k : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords k))
      writerJob := by
  let h := HZDimensionGraphLengthSharpTM2.allDimensionGraphLengthHZAnswerFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro j
  simpa only [decoder_output_eq_writer_input j] using
    h.outputsFun j

noncomputable def decoderAsWriterJobTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (fun k : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords k))
      writerJob :=
  decoderAsWriterJobFiniteComputer.toTM2ComputableInPolyTime

theorem decoderAsWriterJob_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (fun k : CircuitAnswerCanonicalTM2.Job =>
        encode (CircuitAnswerCanonicalTM2.inputWords k))
      writerJob :=
  ⟨decoderAsWriterJobFiniteComputer⟩

/-- One finite TM2 handles the complete HZ answer decoder and final
Boolean assignment writer, from the dimension-carried numeric payload
on every Boolean source and answer. -/
noncomputable def decoderToAssignmentFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (id : List Bool → List Bool)
      (CircuitAnswerCanonicalTM2.answerBits ∘ writerJob) :=
  TM2HeterogeneousComposition.composeFinite
    decoderAsWriterJobFiniteComputer
    HZCircuitAnswerBooleanOutputTM2.canonicalPublicAnswerFiniteComputer

noncomputable def decoderToAssignmentTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (id : List Bool → List Bool)
      (CircuitAnswerCanonicalTM2.answerBits ∘ writerJob) :=
  decoderToAssignmentFiniteComputer.toTM2ComputableInPolyTime

theorem decoderToAssignment_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : HZDimensionGraphLengthSharpTM2.Job =>
        encode (HZDimensionGraphLengthSharpTM2.inputWords j))
      (id : List Bool → List Bool)
      (CircuitAnswerCanonicalTM2.answerBits ∘ writerJob) :=
  ⟨decoderToAssignmentFiniteComputer⟩

/-- The composed machine's output is the exact all-word assignment
function used by the fixed-accuracy Section 4 theorem. -/
theorem decoderToAssignment_output
    (j : HZDimensionGraphLengthSharpTM2.Job) :
    (CircuitAnswerCanonicalTM2.answerBits ∘ writerJob) j =
      assignmentWord j.sourceBits j.answerBits := by
  rfl

/-- On a promised positive circuit, every legal HZ answer is translated
by that concrete decoder-and-writer machine to a Pure-Circuit solution. -/
theorem decoderToAssignment_sound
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
      ((CircuitAnswerCanonicalTM2.answerBits ∘ writerJob)
        ⟨pureCircuitBits C, answerBits⟩) := by
  rw [decoderToAssignment_output]
  exact assignmentWord_solution C hC hpositive
    answerBits haccepted

end HZDimensionGraphLengthSharpFinalTM2
end FairDivision.FE.Hardness
