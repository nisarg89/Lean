import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthRejectInitial
import Mathlib.Tactic

/-!
# Branch-exact source time for the all-word dimension decoder

The old common bound included market work even on degree-invalid graphs.
This branch-exact source time charges only the graph scan there. The
fixed command and its output are unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordInitial

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZGraphLengthGuardRAM
open HZDimensionGraphLengthAllWordSelector
open HZAllBooleanSourceAnswerRAM
open HZGuardedGraphWorkspaceSelector
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM GraphWordAdmissibilityGuardRAM

variable (s : ThresholdMarketScale)

/-- Actual fixed-command cost selected from the graph producer's two
outcomes and the graph guard's two outcomes. -/
noncomputable def sharpDimensionAnswerTime
    (source bits : List Bool) : ℕ :=
  if totalGraphOutputWords source = [] then 15
  else
    match decodePureCircuitWord source with
    | some ⟨n, gates, C⟩ =>
        if (thresholdGraphOfPureCircuit C).IsAdmissible then
          14 + readGraphWordAndCheckCost (n + gates * 4) +
            acceptedGraphHZBackendCost s
              (thresholdGraphOfPureCircuit C) bits + 5
        else
          14 + readGraphWordAndCheckCost (n + gates * 4) + 5
    | none => 15

/-- One all-word run of the same decoder with the graph-invalid branch
charged only for the work it actually executes. -/
theorem sharpDimensionAnswer_initial_run
    (source bits : List Bool) :
    let y := allWordDimensionGraphLengthPayload source bits
    let B := s.allWordDimensionAnswerBound source bits
    ∃ τ, Run B
        (HZDimensionGraphLengthDecoderRAM.dimensionGraphLengthGuardedDecoder s)
        (initEnv (s.sourceAnswerExt source)
          (y.length :: y)) τ
        (sharpDimensionAnswerTime s source bits) ∧
      τ.out = s.allWordDimensionAnswerWords source bits := by
  classical
  rcases totalGraphOutputWords_cases source with
    hempty | ⟨n, gates, C, hdecode, hgraph⟩
  · obtain ⟨τ, hr, hout, _⟩ :=
      s.allWordDimensionAnswer_rejected_initial
        source bits hempty
    refine ⟨τ, ?_, ?_⟩
    · simpa [sharpDimensionAnswerTime, hempty] using hr
    · simpa [allWordDimensionAnswerWords,
        selectedDimensions, hempty,
        sourceAnswerWords] using hout
  · let G := thresholdGraphOfPureCircuit C
    have hnonempty : totalGraphOutputWords source ≠ [] := by
      rw [hgraph]
      exact List.ne_nil_of_length_pos
        (canonicalGraphWord_positive G)
    by_cases hG : G.IsAdmissible
    · obtain ⟨τ, hr, hout⟩ :=
        allWordDimensionAnswer_accepted_initial s
          source bits C hdecode hgraph
      refine ⟨τ, ?_, ?_⟩
      · simpa [sharpDimensionAnswerTime,
          hnonempty, hdecode, hG, G] using hr
      · simpa [allWordDimensionAnswerWords,
          selectedDimensions, sourceAnswerWords,
          hnonempty, hdecode, G] using hout
    · obtain ⟨τ, hr, hout⟩ :=
        allWordDimensionAnswer_accepted_reject_initial s
          source bits C hdecode hgraph hG
      refine ⟨τ, ?_, ?_⟩
      · simpa [sharpDimensionAnswerTime,
          hnonempty, hdecode, hG, G] using hr
      · simpa [allWordDimensionAnswerWords,
          selectedDimensions, sourceAnswerWords,
          guardedThresholdAnswerWords,
          hnonempty, hdecode, hG, G] using hout

end HZDimensionGraphLengthAllWordInitial

namespace ThresholdMarketScale
export HZDimensionGraphLengthAllWordInitial (sharpDimensionAnswerTime sharpDimensionAnswer_initial_run)
end ThresholdMarketScale

end FairDivision.FE.Hardness
