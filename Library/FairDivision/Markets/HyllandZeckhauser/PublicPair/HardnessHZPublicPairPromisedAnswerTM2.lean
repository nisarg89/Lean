import ArithmeticPrograms.Machines.FiniteTM2Polytime
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionNumericPipelineTM2
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalDimensionGraphCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthSharpFinalTM2
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphTM2
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZPublicAlphabetCoreCodec
import Algorithms.Complexity.BooleanCircuits.HardnessTM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# Promised-source Section 4 answer machine

The public pair producer and physical postprocessor are total on all
Boolean source/answer pairs. On a promised canonical Pure-Circuit
source, their numeric tape is exactly the input of the already fixed
all-word HZ decoder and final assignment writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairPromisedAnswerTM2

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZPublicPairDimensionNumericPipelineTM2
open HZPublicPairDimensionGraphShape
open CircuitTotalDimensionGraphCanonicalRAM
open HZDimensionGraphLengthAllWordSelector

structure Job where
  n : ℕ
  gates : ℕ
  circuit : PureCircuit n gates
  wellFormed : circuit.WellFormed
  answerBits : List Bool

def publicPair (j : Job) : List Bool × List Bool :=
  (pureCircuitBits j.circuit, j.answerBits)

def decoderJob (j : Job) :
    HZDimensionGraphLengthSharpTM2.Job :=
  ⟨pureCircuitBits j.circuit, j.answerBits⟩

private theorem selected_shape_canonical (j : Job) :
    (selectedShape (pureCircuitBits j.circuit)).1 = j.n ∧
    (selectedShape (pureCircuitBits j.circuit)).2.1 =
      j.n + j.gates * 4 ∧
    (selectedShape (pureCircuitBits j.circuit)).2.2 =
      thresholdGraphBits
        (thresholdGraphOfPureCircuit j.circuit) := by
  have hs := selectedShape_spec
    (pureCircuitBits j.circuit)
  rw [selected_dimension_graph_canonical
    j.circuit j.wellFormed] at hs
  simp only [List.cons.injEq] at hs
  rcases hs with ⟨hn, hN, _, hgraph⟩
  have hDecoded := congrArg (fun words : List ℕ =>
    HZPublicAlphabetCodec.decodeBooleanCells (encode words)) hgraph
  have hBits : (selectedShape (pureCircuitBits j.circuit)).2.2 =
      thresholdGraphBits (thresholdGraphOfPureCircuit j.circuit) := by
    simpa only [HZPublicAlphabetCodec.decodeBooleanCells_encode_bitWords, Option.some.injEq]
      using hDecoded.symm
  exact ⟨hn.symm, hN.symm, hBits⟩

/-- This is the exact tape identity needed for composition, not an
assumption about the graph or the HZ answer. -/
theorem physical_payload_eq_decoder_input
    (j : Job) :
    HZPublicPairDimensionPrefixRAMExecution.outputWords
        (postJob (publicPair j)) =
      HZDimensionGraphLengthSharpTM2.inputWords
        (decoderJob j) := by
  have hs := selected_shape_canonical j
  have hold :=
    CircuitTotalGraphTM2.allWordGraphTM2_canonical_output
      j.circuit j.wellFormed
  have hdecode := decodePureCircuitWord_roundtrip
    j.circuit
  have hlegacy :=
    HZDimensionGraphLengthAllWordSelector.allWordPayload_accepted
      (pureCircuitBits j.circuit)
      j.answerBits j.circuit hdecode hold
  change _ = allWordDimensionGraphLengthPayload (pureCircuitBits j.circuit) j.answerBits
  rw [hlegacy]
  simp [postJob, publicPair,
    HZPublicPairDimensionPrefixRAMExecution.outputWords,
    hs.1, hs.2.1, hs.2.2,
    HZGraphWordPreprocessorRAM.graphHZPhysicalPayload, bitWords]

/-- Reindex the total pair-to-payload machine by a promised circuit.
The finite machine still executes the same parser and graph program. -/
noncomputable def promisedPayloadFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (fun k : HZDimensionGraphLengthSharpTM2.Job =>
        encode
          (HZDimensionGraphLengthSharpTM2.inputWords k))
      decoderJob := by
  let h := publicPairPhysicalPayloadFiniteComputer
  refine {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun := ?_
    workingAlphabetFinite := h.workingAlphabetFinite }
  intro j
  simpa [physical_payload_eq_decoder_input j]
    using h.outputsFun (publicPair j)

noncomputable def promisedPayloadTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (fun k : HZDimensionGraphLengthSharpTM2.Job =>
        encode
          (HZDimensionGraphLengthSharpTM2.inputWords k))
      decoderJob :=
  promisedPayloadFiniteComputer.toTM2ComputableInPolyTime

theorem promisedPayload_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (fun k : HZDimensionGraphLengthSharpTM2.Job =>
        encode
          (HZDimensionGraphLengthSharpTM2.inputWords k))
      decoderJob :=
  ⟨promisedPayloadFiniteComputer⟩

/-- One concrete finite TM2 computes the Section 4 proposed answer
from a promised source circuit and an arbitrary Boolean HZ answer
word. Correctness for legal HZ answers is supplied by the existing
semantic threshold theorem. -/
noncomputable def promisedPublicAnswerFiniteComputer :
    FairDivision.Optimization.FiniteTM2.FiniteComputer
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (id : List Bool → List Bool)
      (fun j =>
        (CircuitAnswerCanonicalTM2.answerBits ∘
          HZDimensionGraphLengthSharpFinalTM2.writerJob)
          (decoderJob j)) := by
  let h := TM2HeterogeneousComposition.composeFinite
    promisedPayloadFiniteComputer
    HZDimensionGraphLengthSharpFinalTM2.decoderToAssignmentFiniteComputer
  simpa [Function.comp_def] using h

noncomputable def promisedPublicAnswerTM2 :
    Turing.TM2ComputableInPolyTime
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (id : List Bool → List Bool)
      (fun j =>
        (CircuitAnswerCanonicalTM2.answerBits ∘
          HZDimensionGraphLengthSharpFinalTM2.writerJob)
          (decoderJob j)) :=
  promisedPublicAnswerFiniteComputer.toTM2ComputableInPolyTime

theorem promisedPublicAnswer_finitePolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun j : Job =>
        offsetHZAnswerPairBits
          (publicPair j))
      (id : List Bool → List Bool)
      (fun j =>
        (CircuitAnswerCanonicalTM2.answerBits ∘
          HZDimensionGraphLengthSharpFinalTM2.writerJob)
          (decoderJob j)) :=
  ⟨promisedPublicAnswerFiniteComputer⟩

/-- On promised positive sources, the concrete answer machine
computes exactly the manuscript's semantic answer word map. -/
theorem promisedPublicAnswer_eq_manuscript
    (j : Job)
    (hpositive : 0 < j.n + j.gates * 4) :
    (CircuitAnswerCanonicalTM2.answerBits ∘
      HZDimensionGraphLengthSharpFinalTM2.writerJob)
        (decoderJob j) =
      offsetHZToPureCircuitAnswerWord
        claimThreeReleaseScale (publicPair j) := by
  rw [HZDimensionGraphLengthSharpFinalTM2.decoderToAssignment_output]
  exact HZDimensionGraphLengthFinalSolution.assignmentWord_promised
    j.circuit j.wellFormed hpositive j.answerBits

/-- For a legal HZ answer to the released market instance, the
finite machine's output solves the promised Pure-Circuit source. -/
theorem promisedPublicAnswer_sound
    (j : Job)
    (hpositive : 0 < j.n + j.gates * 4)
    (haccepted : restrictedHZThreeValueWordRelation
      claimThreeReleaseScale.claimThreeTargetError
      (pureCircuitWordToOffsetHZMarketWord
        claimThreeReleaseScale
        (pureCircuitBits j.circuit))
      j.answerBits) :
    j.circuit.IsSolutionWord
      ((CircuitAnswerCanonicalTM2.answerBits ∘
        HZDimensionGraphLengthSharpFinalTM2.writerJob)
        (decoderJob j)) := by
  exact HZDimensionGraphLengthSharpFinalTM2.decoderToAssignment_sound
    j.circuit j.wellFormed hpositive
    j.answerBits haccepted

end HZPublicPairPromisedAnswerTM2
end FairDivision.FE.Hardness
