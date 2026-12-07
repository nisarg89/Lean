import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCoordinateStageRAM
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackSelectedRowRAM
import Mathlib.Tactic

/-!
# One paper sorter coordinate with selected feedback wires saved

After the five-gate comparator network, the physical wire-map array
contains the sorted reference at every rank. The capture row saves the
M ranks sampled by the manuscript before the next coordinate resets
the map.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterCaptureStageRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterCoordinateStageRAM
open StrongSpernerFeedbackSelectedRowRAM
open StrongSpernerFeedbackNumeric
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterNumericAddresses
open StrongSpernerSorterStepLoadRAM
open StrongSpernerDescriptorCellStoreRAM
open MarketTagArrayPrefix

/-- Existing fixed sorter stage followed by the fixed selected-rank
capture row. -/
def emitSorterCaptureStage : Com :=
  .seq emitSorterCoordinateStage
    captureSelectedWireRow

/-- The coordinate's descriptor prefix and its persistent selected-
wire prefix both advance to the next coordinate boundary. -/
theorem emitSorterCaptureStage_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 9 < B)
    (hNB : N < B)
    (hMB : M < B)
    (hNM : N * M < B)
    (hK : paperCopyCount N M < B)
    (hsteps :
      paperSorterSteps (paperCopyCount N M) < B)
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
    (hFour : 4 * coordinate.val < B)
    (hCorrectedOutput :
      correctedOutputAddress N M gates
        coordinate.val < B)
    (hFiveSteps :
      5 * paperSorterSteps
        (paperCopyCount N M) < B)
    (hCoordProduct :
      (5 * paperSorterSteps
        (paperCopyCount N M)) *
          coordinate.val < B)
    (hCoordWireBase :
      C.labelStageWires
        (paperPurifyGates N M) +
        (5 * paperSorterSteps
          (paperCopyCount N M)) *
            coordinate.val < B) :
    let q := paperPurifyGates N M
    let rank := paperFeedbackRank N M hN hM
    let D := freePurifyStrongSpernerSorterCircuit
      C hM q
    let start := sorterGateBase
      (C.labelStageGates q) N (q + 1)
      coordinate.val 0
    let finish := sorterGateBase
      (C.labelStageGates q) N (q + 1)
      coordinate.val
      (paperSorterSteps (q + 1))
    let selected := selectedWireWords C hM rank
    Spec B
      (fun σ =>
        σ.vars "sorter.coordinate" =
          coordinate.val ∧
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
        (σ.arrs "sorter.wireMap").length =
          q + 1 ∧
        ScheduleArrays (q + 1) σ ∧
        σ.vars "source.gate.i" = start ∧
        DescriptorPrefixes D start σ ∧
        σ.vars "feedback.unary.limit" = M ∧
        σ.vars "feedback.sampleStride" =
          2 * N * M ∧
        σ.vars "feedback.flatIndex" =
          M * coordinate.val ∧
        PrefixFilled selected
          (σ.arrs "feedback.selectedWire")
          (M * coordinate.val))
      emitSorterCaptureStage
      (fun σ τ =>
        ScheduleArrays (q + 1) τ ∧
        DescriptorPrefixes D finish τ ∧
        τ.vars "source.gate.i" = finish ∧
        τ.vars "sorter.coordinate" =
          coordinate.val ∧
        (τ.arrs "sorter.wireMap").length =
          q + 1 ∧
        PrefixFilled selected
          (τ.arrs "feedback.selectedWire")
          (M * (coordinate.val + 1)) ∧
        τ.vars "feedback.flatIndex" =
          M * (coordinate.val + 1) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (14 + ((21 + 4 + 4) * (q + 1) + 6) +
        ((6 + 6 + 22 +
          ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
          paperSorterSteps (q + 1) + 6) +
        ((18 + 4 + 4 + 4) * M + 6)) := by
  dsimp
  intro σ ⟨hcoordσ, hrawσ,
    holdσ, hfiveσ,
    hcorrectedσ, hlabelσ,
    hcopyσ, hstepσ, hslotσ,
    hzeroσ, hmaplenσ,
    hschedσ, hcursorσ,
    hprefixσ, hunaryLimitσ,
    hstrideσ, hflatσ,
    hselectedσ⟩
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  have hq : paperPurifyGates N M + 1 = paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  obtain ⟨υ, rStage, hschedυ,
    hFinalMapυ, hprefixυ,
    hcursorυ, hcoordυ,
    hmaplenυ, hinυ, houtυ⟩ :=
    (emitSorterCoordinateStage_spec (q := q)
      C hM coordinate hB hNB
      (by simpa only [q, hq] using hK)
      (by simpa only [q, hq] using hsteps)
      hOldWires
      (by simpa only [q, hq] using hFinalWires)
      (by simpa only [q, hq] using hFinalGates)
      hRawBase hFour hCorrectedOutput
      (by simpa only [q, hq] using hFiveSteps)
      (by simpa only [q, hq] using hCoordProduct)
      (by simpa only [q, hq] using hCoordWireBase))
      σ ⟨hcoordσ, hrawσ, holdσ,
        hfiveσ, hcorrectedσ,
        hlabelσ, hcopyσ,
        hstepσ, hslotσ,
        hzeroσ, hmaplenσ,
        hschedσ, hcursorσ,
        hprefixσ⟩
  have hSelectedυ : PrefixFilled
      (selectedWireWords C hM rank)
      (υ.arrs "feedback.selectedWire")
      (M * coordinate.val) := by
    rw [rStage.frame_arr
      "feedback.selectedWire"
        (by decide)]
    exact hselectedσ
  have hUnaryLimitυ :
      υ.vars "feedback.unary.limit" = M := by
    rw [rStage.frame_var
      "feedback.unary.limit" (by decide)]
    exact hunaryLimitσ
  have hStrideυ :
      υ.vars "feedback.sampleStride" =
        2 * N * M := by
    rw [rStage.frame_var
      "feedback.sampleStride"
        (by decide)]
    exact hstrideσ
  have hFlatυ :
      υ.vars "feedback.flatIndex" =
        M * coordinate.val := by
    rw [rStage.frame_var
      "feedback.flatIndex" (by decide)]
    exact hflatσ
  obtain ⟨τ, rCapture,
    hSelectedτ, hFlatτ,
    _, hinτ, houtτ⟩ :=
    (captureSelectedWireRow_spec
      C hN hM coordinate
      (by omega : 2 < B)
      hMB hNM hK hFinalWires)
      υ ⟨hUnaryLimitυ,
        hStrideυ, hFlatυ,
        by simpa [hq] using hFinalMapυ,
        hSelectedυ⟩
  have hScheduleτ :
      ScheduleArrays (q + 1) τ := by
    constructor
    · rw [rCapture.frame_arr
        "sorter.schedule.low" (by decide)]
      exact hschedυ.1
    · rw [rCapture.frame_arr
        "sorter.schedule.high" (by decide)]
      exact hschedυ.2
  have hPrefixτ : DescriptorPrefixes D
      (sorterGateBase
        (C.labelStageGates q) N (q + 1)
        coordinate.val
        (paperSorterSteps (q + 1))) τ := by
    intro f
    rw [rCapture.frame_arr
      f.arrayName
      (by cases f <;> decide)]
    exact hprefixυ f
  have hCursorτ : τ.vars
      "source.gate.i" =
        sorterGateBase
          (C.labelStageGates q) N (q + 1)
          coordinate.val
          (paperSorterSteps (q + 1)) := by
    rw [rCapture.frame_var
      "source.gate.i" (by decide)]
    exact hcursorυ
  have hCoordinateτ :
      τ.vars "sorter.coordinate" =
        coordinate.val := by
    rw [rCapture.frame_var
      "sorter.coordinate" (by decide)]
    exact hcoordυ
  have hMapLengthτ :
      (τ.arrs "sorter.wireMap").length =
        q + 1 := by
    rw [rCapture.frame_arr
      "sorter.wireMap" (by decide)]
    exact hmaplenυ
  exact ⟨τ,
    by simpa [emitSorterCaptureStage]
      using rStage.seq rCapture,
    hScheduleτ, hPrefixτ,
    hCursorτ, hCoordinateτ,
    hMapLengthτ, hSelectedτ,
    hFlatτ,
    by simpa [hinτ] using hinυ,
    by simpa [houtτ] using houtυ⟩

end StrongSpernerSorterCaptureStageRAM
end FairDivision.FE.Hardness
