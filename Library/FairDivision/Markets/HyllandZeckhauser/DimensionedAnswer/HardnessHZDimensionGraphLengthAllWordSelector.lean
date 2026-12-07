import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthAnswerFrame
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthGuardRAM

/-!
# All-Boolean dimension and graph-length tape selector

The total circuit graph producer determines one of two tape shapes.
Rejected source words carry three zero cells and the untouched framed
HZ answer. Accepted words carry the decoded source-wire count, gadget
vertex count, exact graph-word length, graph bits, and answer frame.
This selector records the physical producer's required output; the
all-word source parser and suffix-copy execution proof is separate.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordSelector

open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZGraphWordPreprocessorRAM

/-- The dimensions selected by the all-word graph producer. A rejected
source is sent to the zero-graph default regardless of a syntactically
parsed but otherwise unpromised circuit. -/
noncomputable def selectedDimensions
    (source : List Bool) : ℕ × ℕ :=
  if totalGraphOutputWords source = [] then (0, 0)
  else
    match decodePureCircuitWord source with
    | some ⟨n, gates, _⟩ =>
        (n, n + gates * 4)
    | none => (0, 0)

/-- Exact numeric output requested of the all-word physical producer. -/
noncomputable def allWordDimensionGraphLengthPayload
    (source answerBits : List Bool) : List ℕ :=
  let d := selectedDimensions source
  d.1 :: d.2 ::
    graphLengthAnswerPayload source answerBits

/-- Rejection emits zero dimensions and a zero graph length before the
unmodified answer frame. -/
theorem allWordPayload_rejected
    (source answerBits : List Bool)
    (hempty : totalGraphOutputWords source = []) :
    allWordDimensionGraphLengthPayload source answerBits =
      0 :: 0 :: 0 :: answerBits.length ::
        bitWords answerBits := by
  simp [allWordDimensionGraphLengthPayload,
    selectedDimensions, hempty,
    graphLengthAnswerPayload_empty source answerBits hempty]

/-- Every accepted total graph output has the exact decoded circuit
shape, including inputs that need not satisfy the source search promise. -/
theorem allWordPayload_accepted
    (source answerBits : List Bool)
    {n gates : ℕ} (C : PureCircuit n gates)
    (hdecode : decodePureCircuitWord source =
      some (⟨n, gates, C⟩ : PackedPureCircuit))
    (hgraph : totalGraphOutputWords source =
      bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C))) :
    allWordDimensionGraphLengthPayload source answerBits =
      n :: (n + gates * 4) ::
      (bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C))).length ::
      graphHZPhysicalPayload
        (thresholdGraphOfPureCircuit C)
        answerBits := by
  let G := thresholdGraphOfPureCircuit C
  have hnonempty : totalGraphOutputWords source ≠ [] := by
    rw [hgraph]
    exact List.ne_nil_of_length_pos
      (HZGraphLengthGuardRAM.canonicalGraphWord_positive G)
  rw [hgraph] at hnonempty
  simp only [allWordDimensionGraphLengthPayload, selectedDimensions, ite_eq_right hnonempty,
    hdecode, graphLengthAnswerPayload, hgraph, graphHZPhysicalPayload] <;> rfl

/-- The two producer outcomes are the only possible physical tape
shapes for any Boolean source and HZ answer word. -/
theorem allWordPayload_cases
    (source answerBits : List Bool) :
    allWordDimensionGraphLengthPayload source answerBits =
      0 :: 0 :: 0 :: answerBits.length ::
        bitWords answerBits ∨
      ∃ (n gates : ℕ) (C : PureCircuit n gates),
        decodePureCircuitWord source =
          some (⟨n, gates, C⟩ : PackedPureCircuit) ∧
        allWordDimensionGraphLengthPayload source answerBits =
          n :: (n + gates * 4) ::
          (bitWords (thresholdGraphBits
            (thresholdGraphOfPureCircuit C))).length ::
          graphHZPhysicalPayload
            (thresholdGraphOfPureCircuit C)
            answerBits := by
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · exact Or.inl
      (allWordPayload_rejected source answerBits hempty)
  · exact Or.inr ⟨n, gates, C, hdecode,
      allWordPayload_accepted source answerBits
        C hdecode hgraph⟩

/-- On promised circuits the selector and the concrete typed fixed
producer have literally the same numeric output word. -/
theorem allWordPayload_promised
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.WellFormed) (answerBits : List Bool) :
    allWordDimensionGraphLengthPayload
      (pureCircuitBits C) answerBits =
      HZDimensionGraphLengthProducerRAM.dimensionGraphLengthPackedGraphHZPayload
        C answerBits := by
  have hdecode := decodePureCircuitWord_roundtrip C
  have hgraph :=
    CircuitTotalGraphTM2.allWordGraphTM2_canonical_output C hC
  rw [allWordPayload_accepted
    (pureCircuitBits C) answerBits C hdecode hgraph]
  rfl

end HZDimensionGraphLengthAllWordSelector
end FairDivision.FE.Hardness
