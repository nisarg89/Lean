import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerPaperSorterPrefixPhysicalRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalRawWordRAM
import Mathlib.Tactic

/-!
# Fixed physical source path from prepared banks to the raw paper word

The three-bank preliminary-to-sorter prefix command feeds the exact
sorter/capture, finite-feedback, and word-serializer command. This
module retains explicit initial scalar and schedule-bank premises;
those physical producers are separate remaining leaves.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPreparedRawWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPaperSorterPrefixPhysicalRAM
open StrongSpernerPhysicalRawWordRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterNumericAddresses
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerGateWordWriterRAM LiteralBitEmitterRAM
open RAMArrayBankRename

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) +
    (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) +
    (N * M) * q

/-- One fixed command from zero-prefix final arrays and prepared
intermediate banks to the exact raw paper source word. -/
def producePreparedPaperRawWord : Com :=
  .seq producePaperSorterPrefix emitPaperRawWord

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem prefixVars :
    producePaperSorterPrefix.wvars.eraseDups =
      ["source.gate.i", "raw.gate.i", "source.kind", "source.arg0", "source.arg1",
        "block.base", "block.resultSlot", "block.resultAddress", "block.slot",
        "block.out0", "block.out1", "block.out2", "block.out3", "block.out4",
        "block.out5", "block.out6", "block.out7", "block.out8", "block.out",
        "block.input", "block.prev0", "block.prev1", "gate.bit0", "gate.bit1",
        "gate.arity", "gate.u", "gate.v", "gate.w", "base.gate.count"] := by
  decide_cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem prefixArrays :
    producePaperSorterPrefix.warrs.eraseDups =
      ["base.tag0", "base.tag1", "base.arity", "base.first", "base.second", "base.third",
        "block.previousWire", "source.tag0", "source.tag1", "source.arity", "source.first",
        "source.second", "source.third"] := by
  decide_cbv

/-- All scalar values and array lengths still needed by the sorter
append after the preliminary prefix copy. -/
def SorterPrepared
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (q : ℕ) (σ : Env) : Prop :=
  σ.vars "sorter.coordinate.limit" = N ∧
  σ.vars "sorter.rawGateBase" =
    N * unaryDecoderGates M + gates ∧
  σ.vars "sorter.oldWires" =
    C.labelStageWires q ∧
  σ.vars "sorter.fiveSteps" =
    5 * paperSorterSteps (q + 1) ∧
  σ.vars "sorter.correctedGates" =
    N * unaryDecoderGates M + gates + N * 4 ∧
  σ.vars "sorter.labelBase" =
    labelBoolWireBase N M q ∧
  σ.vars "sorter.copy.limit" = q + 1 ∧
  σ.vars "sorter.step.limit" =
    paperSorterSteps (q + 1) ∧
  σ.vars "sorter.slot.limit" = 5 ∧
  σ.vars "sorter.zero" = 0 ∧
  (σ.arrs "sorter.wireMap").length = q + 1 ∧
  ScheduleArrays (q + 1) σ ∧
  σ.vars "feedback.unary.limit" = M ∧
  σ.vars "feedback.sampleStride" =
    2 * N * M ∧
  (σ.arrs "feedback.selectedWire").length =
    N * M ∧
  σ.vars "feedback.i.limit" = N * M ∧
  σ.vars "source.wires" =
    C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5 ∧
  σ.vars "source.gates" =
    C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5 ∧
  σ.vars "source.gate.count" =
    C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5

/-- The prepared source path emits precisely the computable raw paper
circuit word. The final fanout transform is a separate physical stage. -/
theorem producePreparedPaperRawWord_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hB : 13 < B)
    (hBaseGatesB :
      baseGates N M (paperPurifyGates N M) < B)
    (hinputs :
      paperCopyCount N M * (N * M) < B)
    (hgates :
      paperCopyCount N M *
        C.correctedUnaryGates < B)
    (hwhole :
      baseWires N M (paperPurifyGates N M) +
        9 * (paperCopyCount N M *
          C.correctedUnaryGates) + 8 < B)
    (hwires :
      baseWires N M (paperPurifyGates N M) +
        (paperCopyCount N M *
          C.correctedUnaryGates) * 9 < B)
    (hPrelimGatesB :
      C.labelStageGates
        (paperPurifyGates N M) < B)
    (hNB : N < B) (hMB : M < B)
    (hNM : N * M < B)
    (hK : paperCopyCount N M < B)
    (hsteps :
      paperSorterSteps
        (paperCopyCount N M) < B)
    (hOldWires :
      C.labelStageWires
        (paperPurifyGates N M) < B)
    (hFinalWires :
      C.labelStageWires
        (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hFinalGates :
      C.labelStageGates
        (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hRawBase :
      N * unaryDecoderGates M + gates < B)
    (hFiveSteps :
      5 * paperSorterSteps
        (paperCopyCount N M) < B)
    (hCoordinateBounds :
      ∀ coordinate : Fin N,
        4 * coordinate.val < B ∧
        correctedOutputAddress N M gates
          coordinate.val < B ∧
        (5 * paperSorterSteps
          (paperCopyCount N M)) *
            coordinate.val < B ∧
        C.labelStageWires
          (paperPurifyGates N M) +
          (5 * paperSorterSteps
            (paperCopyCount N M)) *
              coordinate.val < B) :
    let q := paperPurifyGates N M
    let K := paperCopyCount N M
    let n := C.labelStageWires q +
      (N * paperSorterSteps K) * 5
    let G := C.labelStageGates q +
      (N * paperSorterSteps K) * 5
    Spec B
      (fun σ =>
        RotatedPaperReady C hM q σ ∧
        DescriptorPrefixes
          (freePurifyStrongSpernerSorterCircuit
            C hM q) 0 σ ∧
        SorterPrepared C hN hM q σ)
      producePreparedPaperRawWord
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (strongSpernerRawPaperSourceBits
            C hN hM) ∧
        StrongSpernerGateDescriptorRAM.GateDescriptorArrays
          (strongSpernerPaperCircuitFin C hN hM) τ ∧
        τ.vars "source.wires" = n ∧
        τ.vars "source.gates" = G ∧
        τ.vars "source.gate.count" = G)
      ((preliminaryCost C q + 2 +
        (32 * C.labelStageGates q + 6)) +
        (((2 + ((14 + ((21 + 4 + 4) * K + 6) +
          ((6 + 6 + 22 +
            ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
            paperSorterSteps K + 6) +
          ((18 + 4 + 4 + 4) * M + 6) + 4 + 4) *
          N + 6)) +
          ((41 + 4 + 4) * (N * M) + 6) +
          ((40 * n.size + 24) +
            (40 * G.size + 24) +
            ((26 + gateWriterBudget n) * G + 6))))) := by
  dsimp
  intro σ ⟨hReadyσ, hEmptyσ,
    hSorterσ⟩
  let q := paperPurifyGates N M
  have hq : paperPurifyGates N M + 1 = paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  obtain ⟨υ, rPrefix, _,
    hPrefixυ, hCursorυ,
    hinυ, houtυ⟩ :=
    (producePaperSorterPrefix_spec
      (q := paperPurifyGates N M) C hM (by omega : 9 < B)
      hBaseGatesB
      (by simpa only [hq] using hinputs)
      (by
        change (paperPurifyGates N M + 1) * C.correctedUnaryGates < B
        exact hq.symm ▸ hgates)
      (by
        change baseWires N M q + 9 * ((paperPurifyGates N M + 1) * C.correctedUnaryGates) + 8 < B
        exact hq.symm ▸ hwhole)
      (by
        change baseWires N M q + ((paperPurifyGates N M + 1) * C.correctedUnaryGates) * 9 < B
        exact hq.symm ▸ hwires)
      hPrelimGatesB
      (by simpa only [hq] using hFinalWires))
      σ ⟨hReadyσ, hEmptyσ⟩
  have hSorterυ : SorterPrepared
      C hN hM q υ := by
    rcases hSorterσ with
      ⟨hCoord, hRaw, hOld,
        hFive, hCorrected, hLabel,
        hCopy, hStep, hSlot,
        hZero, hMapLen, hSchedule,
        hUnary, hStride,
        hSelectedLen, hFeedbackLimit,
        hWires, hGates, hCount⟩
    refine ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [rPrefix.frame_var
        "sorter.coordinate.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hCoord
    · rw [rPrefix.frame_var
        "sorter.rawGateBase" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hRaw
    · rw [rPrefix.frame_var
        "sorter.oldWires" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hOld
    · rw [rPrefix.frame_var
        "sorter.fiveSteps" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hFive
    · rw [rPrefix.frame_var
        "sorter.correctedGates" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hCorrected
    · rw [rPrefix.frame_var
        "sorter.labelBase" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hLabel
    · rw [rPrefix.frame_var
        "sorter.copy.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hCopy
    · rw [rPrefix.frame_var
        "sorter.step.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hStep
    · rw [rPrefix.frame_var
        "sorter.slot.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hSlot
    · rw [rPrefix.frame_var
        "sorter.zero" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hZero
    · rw [rPrefix.frame_arr
        "sorter.wireMap" (by rw [← List.mem_eraseDups, prefixArrays]; decide)]
      exact hMapLen
    · rcases hSchedule with ⟨hLow, hHigh⟩
      constructor
      · rw [rPrefix.frame_arr
          "sorter.schedule.low" (by rw [← List.mem_eraseDups, prefixArrays]; decide)]
        exact hLow
      · rw [rPrefix.frame_arr
          "sorter.schedule.high" (by rw [← List.mem_eraseDups, prefixArrays]; decide)]
        exact hHigh
    · rw [rPrefix.frame_var
        "feedback.unary.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hUnary
    · rw [rPrefix.frame_var
        "feedback.sampleStride" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hStride
    · rw [rPrefix.frame_arr
        "feedback.selectedWire" (by rw [← List.mem_eraseDups, prefixArrays]; decide)]
      exact hSelectedLen
    · rw [rPrefix.frame_var
        "feedback.i.limit" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hFeedbackLimit
    · rw [rPrefix.frame_var
        "source.wires" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hWires
    · rw [rPrefix.frame_var
        "source.gates" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hGates
    · rw [rPrefix.frame_var
        "source.gate.count" (by rw [← List.mem_eraseDups, prefixVars]; decide)]
      exact hCount
  rcases hSorterυ with
    ⟨hCoordυ, hRawυ,
      hOldυ, hFiveυ,
      hCorrectedυ, hLabelυ,
      hCopyυ, hStepυ,
      hSlotυ, hZeroυ,
      hMapLenυ, hScheduleυ,
      hUnaryυ, hStrideυ,
      hSelectedLenυ,
      hFeedbackLimitυ,
      hWiresυ, hGatesυ,
      hCountυ⟩
  obtain ⟨τ, rRaw, hRawOut, hRawArrays, hRawWires, hRawGates, hRawCount⟩ :=
    (emitPaperRawWord_spec C hN hM
      hB hNB hMB hNM hK hsteps
      hOldWires hFinalWires hFinalGates
      hRawBase hFiveSteps
      hCoordinateBounds)
      υ ⟨hCoordυ, hRawυ,
        hOldυ, hFiveυ,
        hCorrectedυ, hLabelυ,
        hCopyυ, hStepυ, hSlotυ, hZeroυ,
        hMapLenυ, hScheduleυ, hCursorυ, hPrefixυ,
        hUnaryυ, hStrideυ, hSelectedLenυ, hFeedbackLimitυ,
        hWiresυ, hGatesυ, hCountυ⟩
  let finalWires (k : ℕ) := C.labelStageWires q + (N * paperSorterSteps k) * 5
  let finalGates (k : ℕ) := C.labelStageGates q + (N * paperSorterSteps k) * 5
  let clock (k : ℕ) :=
    ((2 + ((14 + ((21 + 4 + 4) * k + 6) +
      ((6 + 6 + 22 + ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
        paperSorterSteps k + 6) +
      ((18 + 4 + 4 + 4) * M + 6) + 4 + 4) * N + 6)) +
      ((41 + 4 + 4) * (N * M) + 6) +
      ((40 * (finalWires k).size + 24) + (40 * (finalGates k).size + 24) +
        ((26 + gateWriterBudget (finalWires k)) * finalGates k + 6)))
  have rRawAtCopyCount : Run B emitPaperRawWord υ τ (clock (paperCopyCount N M)) :=
    Eq.mp (congrArg (fun k => Run B emitPaperRawWord υ τ (clock k)) hq) rRaw
  have rAll : Run B producePreparedPaperRawWord σ τ
      ((preliminaryCost C q + 2 + (32 * C.labelStageGates q + 6)) +
        clock (paperCopyCount N M)) := rPrefix.seq rRawAtCopyCount
  have hOutput : τ.out = σ.out ++ bitWords (strongSpernerRawPaperSourceBits C hN hM) :=
    hRawOut.trans (congrArg (fun out => out ++ bitWords (strongSpernerRawPaperSourceBits C hN hM)) houtυ)
  exact ⟨τ, rAll, hOutput, hRawArrays,
    hRawWires.trans (congrArg finalWires hq),
    hRawGates.trans (congrArg finalGates hq),
    hRawCount.trans (congrArg finalGates hq)⟩

end StrongSpernerPreparedRawWordRAM
end FairDivision.FE.Hardness
