import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionGraphRAMExecution
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionGuardCodec
import Mathlib.Tactic

/-! Every selected all-word graph output has a dimension, guard, and
Boolean graph suffix, including the rejected zero branch.  -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionGraphShape

open LiteralBitEmitterRAM
open CircuitDimensionGraphRAMExecution

/-- The rejected source is represented by zero dimensions and an
empty graph. The accepted source is the emitted threshold graph. -/
theorem selected_shape (source : List Bool) :
    ∃ shape : ℕ × ℕ × List Bool,
      totalDimensionGraphOutputWords source =
        shape.1 :: shape.2.1 :: 0 ::
          bitWords shape.2.2 := by
  have h := (Classical.choose_spec
    (totalCircuitDimensionGraph_initial_run source)).2
  rcases h with hbad | hgood
  · refine ⟨(0, 0, []), ?_⟩
    simpa [totalDimensionGraphOutputWords,
      bitWords] using hbad.2
  · rcases hgood with
      ⟨n, gates, C, _, _, _, _, hout⟩
    refine ⟨(n, n + gates * 4,
      thresholdGraphBits
        (thresholdGraphOfPureCircuit C)), ?_⟩
    simpa [totalDimensionGraphOutputWords]
      using hout

/-- A chosen shape is used solely to reindex the finite-machine
composition. The machine itself computes the graph. -/
noncomputable def selectedShape
    (source : List Bool) : ℕ × ℕ × List Bool :=
  Classical.choose (selected_shape source)

theorem selectedShape_spec (source : List Bool) :
    totalDimensionGraphOutputWords source =
      (selectedShape source).1 ::
      (selectedShape source).2.1 :: 0 ::
        bitWords (selectedShape source).2.2 :=
  Classical.choose_spec (selected_shape source)

/-- A source rejected by the public Pure-Circuit decoder follows the
three-zero branch; the accepted trace would contradict the decoder. -/
theorem selected_invalid
    (source : List Bool)
    (hbad : decodePureCircuitWord source = none) :
    totalDimensionGraphOutputWords source = [0, 0, 0] := by
  have h := (Classical.choose_spec
    (totalCircuitDimensionGraph_initial_run source)).2
  rcases h with hzero | hgood
  · simpa [totalDimensionGraphOutputWords] using hzero.2
  · rcases hgood with
      ⟨n, gates, C, _, _, hdecode, _, _⟩
    rw [hbad] at hdecode
    cases hdecode

end HZPublicPairDimensionGraphShape
end FairDivision.FE.Hardness
