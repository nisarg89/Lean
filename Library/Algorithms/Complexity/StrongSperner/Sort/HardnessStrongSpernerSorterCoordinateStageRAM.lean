import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCoordinateSetupRAM
import Mathlib.Tactic

/-!
# One complete coordinate of the physical paper sorter

This fixed program computes the coordinate's scalar addresses, fills
its `q+1` input-wire map, then writes all five-gate comparator blocks.
The state after the coordinate has the exact descriptor prefix needed
by the next coordinate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterCoordinateStageRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterInputTableRAM
open StrongSpernerSorterCoordinateRAM
open StrongSpernerSorterCoordinateSetupRAM
open StrongSpernerSorterNumericAddresses
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterScheduleWords
open StrongSpernerDescriptorCellStoreRAM

/-- Setup, input map, and bitonic comparator traversal. -/
def emitSorterCoordinateStage : Com :=
  .seq prepareSorterCoordinate
    (.seq emitSorterInputTable
      emitSorterCoordinate)

/-- Exact coordinate-local producer contract.  Arithmetic bounds are
stated explicitly, so the later global size lemma can discharge them
without changing the command or semantic proof. -/
theorem emitSorterCoordinateStage_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 9 < B)
    (hNB : N < B)
    (hK : q + 1 < B)
    (hsteps : paperSorterSteps (q + 1) < B)
    (hOldWires : C.labelStageWires q < B)
    (hFinalWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hFinalGates :
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hRawBase :
      N * unaryDecoderGates M + gates < B)
    (hFour : 4 * coordinate.val < B)
    (hCorrectedOutput :
      correctedOutputAddress N M gates
        coordinate.val < B)
    (hFiveSteps :
      5 * paperSorterSteps (q + 1) < B)
    (hCoordProduct :
      (5 * paperSorterSteps (q + 1)) *
        coordinate.val < B)
    (hCoordWireBase :
      C.labelStageWires q +
        (5 * paperSorterSteps (q + 1)) *
          coordinate.val < B) :
    let D := freePurifyStrongSpernerSorterCircuit
      C hM q
    let start := sorterGateBase
      (C.labelStageGates q) N (q + 1)
      coordinate.val 0
    let finish := sorterGateBase
      (C.labelStageGates q) N (q + 1)
      coordinate.val
      (paperSorterSteps (q + 1))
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
        DescriptorPrefixes D start σ)
      emitSorterCoordinateStage
      (fun σ τ =>
        ScheduleArrays (q + 1) τ ∧
        WireMapArray
          (comparatorNetworkConstruction
            (paperBitonicSteps (q + 1)) 0
            (parallelSorterBefore
              (C.labelStageOutputWireAt hM)
              coordinate)
            (parallelSorterOutputWire
              (C.labelStageWires_pos q)
              coordinate)).2 τ ∧
        DescriptorPrefixes D finish τ ∧
        τ.vars "source.gate.i" = finish ∧
        τ.vars "sorter.coordinate" =
          coordinate.val ∧
        (τ.arrs "sorter.wireMap").length =
          q + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (14 + ((21 + 4 + 4) * (q + 1) + 6) +
        ((6 + 6 + 22 +
          ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
          paperSorterSteps (q + 1) + 6)) := by
  dsimp
  intro σ ⟨hCoordσ, hRawσ,
    hOldσ, hFiveσ,
    hCorrectedσ, hLabelBaseσ,
    hCopyLimitσ, hStepLimitσ,
    hSlotLimitσ, hZeroσ,
    hMapLengthσ, hScheduleσ,
    hCursorσ, hPrefixσ⟩
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  let start := sorterGateBase
    (C.labelStageGates q) N (q + 1)
    coordinate.val 0
  let finish := sorterGateBase
    (C.labelStageGates q) N (q + 1)
    coordinate.val
    (paperSorterSteps (q + 1))
  obtain ⟨υ, rSetup, hOutputυ,
    hCoordBaseυ, hArrυ,
    hinυ, houtυ⟩ :=
    (prepareSorterCoordinate_spec
      N M gates (q + 1)
      (C.labelStageWires q)
      coordinate.val B
      hB (coordinate.isLt.trans hNB)
      hRawBase hFour
      hCorrectedOutput
      hOldWires hFiveSteps
      hCoordProduct hCoordWireBase)
      σ ⟨hCoordσ, hRawσ,
        hOldσ, hFiveσ⟩
  have hInputPre :
      υ.vars "sorter.copy.limit" = q + 1 ∧
      υ.vars "sorter.correctedGates" =
        N * unaryDecoderGates M + gates + N * 4 ∧
      υ.vars "sorter.correctedOutputGate" =
        correctedOutputAddress N M gates
          coordinate.val ∧
      υ.vars "sorter.labelBase" =
        labelBoolWireBase N M q ∧
      (υ.arrs "sorter.wireMap").length =
        q + 1 := by
    refine ⟨?_, ?_, hOutputυ,
      ?_, ?_⟩
    · rw [rSetup.frame_var
        "sorter.copy.limit" (by decide)]
      exact hCopyLimitσ
    · rw [rSetup.frame_var
        "sorter.correctedGates"
          (by decide)]
      exact hCorrectedσ
    · rw [rSetup.frame_var
        "sorter.labelBase" (by decide)]
      exact hLabelBaseσ
    · rw [hArrυ]
      exact hMapLengthσ
  obtain ⟨θ, rInput, hMapθ,
    hCopyθ, hinθ, houtθ⟩ :=
    (emitSorterInputTable_spec
      C hM coordinate hB hK
      hOldWires) υ hInputPre
  have hStepPre :
      θ.vars "sorter.step.limit" =
        paperSorterSteps (q + 1) ∧
      θ.vars "sorter.coordinateBase" =
        C.labelStageWires q +
          5 * paperSorterSteps (q + 1) *
            coordinate.val ∧
      θ.vars "sorter.slot.limit" = 5 ∧
      θ.vars "sorter.zero" = 0 ∧
      θ.vars "source.gate.i" = start ∧
      ScheduleArrays (q + 1) θ ∧
      WireMapArray
        (parallelSorterBefore
          (C.labelStageOutputWireAt (q := q) hM)
          coordinate) θ ∧
      DescriptorPrefixes D start θ := by
    refine ⟨?_, ?_, ?_, ?_,
      ?_, ?_, hMapθ, ?_⟩
    · rw [rInput.frame_var
        "sorter.step.limit" (by decide)]
      rw [rSetup.frame_var
        "sorter.step.limit" (by decide)]
      exact hStepLimitσ
    · rw [rInput.frame_var
        "sorter.coordinateBase"
          (by decide)]
      exact hCoordBaseυ
    · rw [rInput.frame_var
        "sorter.slot.limit" (by decide)]
      rw [rSetup.frame_var
        "sorter.slot.limit" (by decide)]
      exact hSlotLimitσ
    · rw [rInput.frame_var
        "sorter.zero" (by decide)]
      rw [rSetup.frame_var
        "sorter.zero" (by decide)]
      exact hZeroσ
    · rw [rInput.frame_var
        "source.gate.i" (by decide)]
      rw [rSetup.frame_var
        "source.gate.i" (by decide)]
      exact hCursorσ
    · have r := rSetup.seq rInput
      constructor
      · rw [r.frame_arr
          "sorter.schedule.low"
            (by decide)]
        exact hScheduleσ.1
      · rw [r.frame_arr
          "sorter.schedule.high"
            (by decide)]
        exact hScheduleσ.2
    · intro f
      have r := rSetup.seq rInput
      rw [r.frame_arr
        f.arrayName
        (by cases f <;> decide)]
      exact hPrefixσ f
  obtain ⟨η, rCoordinate,
    hScheduleη, hFinalMapη,
    hPrefixη, hCursorη,
    _, hinη, houtη⟩ :=
    (emitSorterCoordinate_spec
      (C.labelStageWires_pos q)
      (freePurifyStrongSpernerCircuit
        C hM q)
      (C.labelStageOutputWireAt hM)
      coordinate
      (by omega) hK hsteps
      hFinalWires hFinalGates)
      θ hStepPre
  have hCoordinateη :
      η.vars "sorter.coordinate" =
        coordinate.val := by
    have r := rSetup.seq
      (rInput.seq rCoordinate)
    rw [r.frame_var
      "sorter.coordinate" (by decide)]
    exact hCoordσ
  have hMapLengthη :
      (η.arrs "sorter.wireMap").length =
        q + 1 := by
    rw [show η.arrs "sorter.wireMap" =
      wireWords _ from hFinalMapη,
      wireWords_length]
  exact ⟨η,
    by simpa [emitSorterCoordinateStage, Nat.add_assoc]
      using rSetup.seq
        (rInput.seq rCoordinate),
    hScheduleη, hFinalMapη, hPrefixη,
    hCursorη, hCoordinateη,
    hMapLengthη,
    by simpa [hinη, hinθ] using hinυ,
    by simpa [houtη, houtθ]
      using houtυ⟩

end StrongSpernerSorterCoordinateStageRAM
end FairDivision.FE.Hardness
