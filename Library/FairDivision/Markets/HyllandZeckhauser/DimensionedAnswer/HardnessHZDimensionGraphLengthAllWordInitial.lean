import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthAllWordSelector
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZDimensionGraphLengthPositiveRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZAllBooleanSourceAnswerRAM
import Mathlib.Tactic

/-!
# Concrete all-Boolean dimension-carried answer initial states

The same input-derived zeroed arrays as the public graph-length answer
stage suffice after adding two dimension cells. The numeric bound adds
only the two dimension values and the physical input length. Rejected
source words take the zero-graph branch; accepted dense graph words
enter the fixed positive branch and are checked for admissibility.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDimensionGraphLengthAllWordInitial

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame
open HZGraphLengthGuardRAM
open HZDimensionGraphLengthDecoderRAM
open HZDimensionGraphLengthAllWordSelector
open HZAllBooleanSourceAnswerRAM
open HZGuardedGraphWorkspaceSelector
open HZGraphWordPreprocessorRAM
open GraphWordAdmissibilityGuardRAM
open HZGuardedGraphBackendRAM
open MarketTotalWorkspaceSelector

variable (s : ThresholdMarketScale)

/-- Exact numeric request emitted to the final assignment writer. -/
noncomputable def allWordDimensionAnswerWords
    (source bits : List Bool) : List ℕ :=
  let d := selectedDimensions source
  d.1 :: d.2 :: s.sourceAnswerWords source bits

/-- A public branch-selected word bound with slack for the two carried
dimension cells and the outer physical length cell. -/
noncomputable def allWordDimensionAnswerBound
    (source bits : List Bool) : ℕ :=
  let d := selectedDimensions source
  s.sourceAnswerWordBound source bits + 2 +
    d.1 + d.2 +
    (allWordDimensionGraphLengthPayload source bits).length + 20

/-- Every physical input cell of the dimension-carried answer command
fits the chosen numeric word bound. -/
theorem allWordDimensionAnswerInput_bounded
    (source bits : List Bool) :
    let y := allWordDimensionGraphLengthPayload source bits
    let B := allWordDimensionAnswerBound s source bits
    (initEnv (s.sourceAnswerExt source)
      (y.length :: y)).InpBounded B := by
  let d := selectedDimensions source
  let x := graphLengthAnswerPayload source bits
  let y := allWordDimensionGraphLengthPayload source bits
  let B₀ := s.sourceAnswerWordBound source bits + 2
  let B := allWordDimensionAnswerBound s source bits
  have hy : y = d.1 :: d.2 :: x := rfl
  have hOld := s.allSourceAnswer_input_bounded source bits
  have hle : B₀ ≤ B := by
    dsimp [B, B₀, allWordDimensionAnswerBound]
    omega
  change ∀ u ∈ y.length :: y, u < B
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · change y.length < B₀ + d.1 + d.2 + y.length + 20
    omega
  rw [hy] at hu
  rcases List.mem_cons.mp hu with hfirst | hu
  · subst u
    change d.1 < B₀ + d.1 + d.2 + y.length + 20
    omega
  rcases List.mem_cons.mp hu with hsecond | hu
  · subst u
    change d.2 < B₀ + d.1 + d.2 + y.length + 20
    omega
  have huOld : u < B₀ :=
    hOld u (by simpa [initEnv, x] using
      (List.mem_cons_of_mem x.length hu))
  exact huOld.trans_le hle

/-- On rejected sources the fixed decoder writes two zero dimensions
and never inspects the HZ answer frame. -/
theorem allWordDimensionAnswer_rejected_initial
    (source bits : List Bool)
    (hempty : totalGraphOutputWords source = []) :
    let y := allWordDimensionGraphLengthPayload source bits
    let B := allWordDimensionAnswerBound s source bits
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        (initEnv (s.sourceAnswerExt source)
          (y.length :: y)) τ 15 ∧
      τ.out = [0, 0] ∧
      τ.inp = bits.length :: bitWords bits := by
  let y := allWordDimensionGraphLengthPayload source bits
  let B := allWordDimensionAnswerBound s source bits
  have hy : y = 0 :: 0 :: 0 :: bits.length :: bitWords bits :=
    allWordPayload_rejected source bits hempty
  have hB : 1 < B := by
    dsimp [B, allWordDimensionAnswerBound]
    omega
  obtain ⟨τ, hr, hout, hin⟩ :=
    (dimensionGraphLength_zero_spec s B 0 0
      (bits.length :: bitWords bits) hB)
      (initEnv (s.sourceAnswerExt source)
        (y.length :: y))
      ⟨by simpa [y, hy] using
          (show (initEnv (s.sourceAnswerExt source)
            (y.length :: y)).inp = y.length :: y by rfl),
        allWordDimensionAnswerInput_bounded s source bits⟩
  refine ⟨τ, hr, ?_, hin⟩
  simpa [initEnv] using hout

/-- In particular, syntactically malformed Pure-Circuit source words
have the same explicit zero-dimension answer run. -/
theorem allWordDimensionAnswer_malformed_initial
    (source bits : List Bool)
    (hbad : decodePureCircuitWord source = none) :
    let y := allWordDimensionGraphLengthPayload source bits
    let B := allWordDimensionAnswerBound s source bits
    ∃ τ, Run B
        (dimensionGraphLengthGuardedDecoder s)
        (initEnv (s.sourceAnswerExt source)
          (y.length :: y)) τ 15 ∧
      τ.out = [0, 0] ∧
      τ.inp = bits.length :: bitWords bits := by
  exact allWordDimensionAnswer_rejected_initial s
    source bits
    (CircuitTotalGraphRAMExecution.totalGraphOutputWords_invalid
      source hbad)

end HZDimensionGraphLengthAllWordInitial

namespace ThresholdMarketScale
export HZDimensionGraphLengthAllWordInitial
  (allWordDimensionAnswerWords allWordDimensionAnswerBound allWordDimensionAnswerInput_bounded
    allWordDimensionAnswer_rejected_initial allWordDimensionAnswer_malformed_initial)
end ThresholdMarketScale

end FairDivision.FE.Hardness
