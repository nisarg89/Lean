import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphTM2
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZCircuitGraphPackedAnswerRAM

/-!
# Public graph-length delimiter for the all-word FE answer path

The total source graph producer emits either a canonical Boolean graph
word or the empty word. A separate graph-length cell distinguishes the
empty rejection from the following framed HZ answer. The outer RAM
length cell is still supplied by the TM2 wrapper.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphLengthAnswerFrame

open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphWordPreprocessorRAM


/-- The total circuit graph producer has exactly two semantic output
shapes on every Boolean source word. -/
theorem totalGraphOutputWords_cases
    (source : List Bool) :
    totalGraphOutputWords source = [] ∨
      ∃ (n gates : ℕ) (C : PureCircuit n gates),
        decodePureCircuitWord source =
          some (⟨n, gates, C⟩ : PackedPureCircuit) ∧
        totalGraphOutputWords source =
          bitWords (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) := by
  let τ := Classical.choose
    (totalCircuitGraph_initial_run source)
  have hresult :=
    (Classical.choose_spec
      (totalCircuitGraph_initial_run source)).2
  change τ.out = [] ∨
    ∃ (n gates : ℕ) (C : PureCircuit n gates),
      decodePureCircuitWord source =
        some (⟨n, gates, C⟩ : PackedPureCircuit) ∧
      τ.out = bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C))
  rcases hresult with hbad | hgood
  · exact Or.inl hbad.2
  · rcases hgood with
      ⟨n, gates, C, hdecode, _, hout⟩
    exact Or.inr ⟨n, gates, C, hdecode, hout⟩

/-- Exact numeric payload between the outer TM2 length cell and the
fixed graph-length guard. -/
noncomputable def graphLengthAnswerPayload
    (source answerBits : List Bool) : List ℕ :=
  let graphWords := totalGraphOutputWords source
  graphWords.length :: graphWords ++
    (answerBits.length :: bitWords answerBits)

/-- Any source whose total graph output is empty gives a zero
graph-length cell, so the answer frame cannot be read as a graph. -/
theorem graphLengthAnswerPayload_empty
    (source answerBits : List Bool)
    (hempty : totalGraphOutputWords source = []) :
    graphLengthAnswerPayload source answerBits =
      0 :: answerBits.length :: bitWords answerBits := by
  rw [graphLengthAnswerPayload, hempty]
  rfl

/-- In particular, a syntactically invalid source takes the zero
length path. -/
theorem graphLengthAnswerPayload_invalid
    (source answerBits : List Bool)
    (hbad : decodePureCircuitWord source = none) :
    graphLengthAnswerPayload source answerBits =
      0 :: answerBits.length :: bitWords answerBits :=
  graphLengthAnswerPayload_empty source answerBits
    (totalGraphOutputWords_invalid source hbad)

/-- Promised source words give the exact graph word followed by the
unmodified HZ answer frame. -/
theorem graphLengthAnswerPayload_canonical
    {n gates : ℕ} (C : PureCircuit n gates)
    (hC : C.WellFormed) (answerBits : List Bool) :
    graphLengthAnswerPayload
        (pureCircuitBits C) answerBits =
      (bitWords (thresholdGraphBits
        (thresholdGraphOfPureCircuit C))).length ::
      graphHZPhysicalPayload
        (thresholdGraphOfPureCircuit C)
        answerBits := by
  have hgraph :=
    CircuitTotalGraphTM2.allWordGraphTM2_canonical_output
      C hC
  simp [graphLengthAnswerPayload, hgraph,
    graphHZPhysicalPayload]

/-- The second-stage physical tape has one outer length cell; the
first cell of the payload is the graph-only length. -/
noncomputable def graphLengthPhysicalTape
    (source answerBits : List Bool) : List ℕ :=
  let payload := graphLengthAnswerPayload source answerBits
  payload.length :: payload

theorem graphLengthPhysicalTape_invalid
    (source answerBits : List Bool)
    (hbad : decodePureCircuitWord source = none) :
    graphLengthPhysicalTape source answerBits =
      (answerBits.length + 2) :: 0 ::
        answerBits.length :: bitWords answerBits := by
  rw [graphLengthPhysicalTape,
    graphLengthAnswerPayload_invalid source answerBits hbad]
  simp [bitWords]

end HZGraphLengthAnswerFrame
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.HZDimensionGraphLengthProducerRAM

open LiteralBitEmitterRAM CircuitGraphPackedAnswerRAM

/-- Exact numeric tape after the producer finishes. -/
def dimensionGraphLengthPackedGraphHZPayload
    {n m : ℕ} (C : PureCircuit n m)
    (answerBits : List Bool) : List ℕ :=
  let G := thresholdGraphOfPureCircuit C
  n :: (n + m * 4) ::
    (bitWords (thresholdGraphBits G)).length ::
      circuitGraphHZPayload C answerBits

end FairDivision.FE.Hardness.HZDimensionGraphLengthProducerRAM

namespace FairDivision.FE.Hardness.HZGraphLengthGuardRAM

/-- A polynomial numeric bound sufficient for the zero-graph branch. -/
def emptyGraphAnswerWordBound
    (answerBits : List Bool) : ℕ :=
  10 * (answerBits.length + 2) ^ 2 + 11

end FairDivision.FE.Hardness.HZGraphLengthGuardRAM
