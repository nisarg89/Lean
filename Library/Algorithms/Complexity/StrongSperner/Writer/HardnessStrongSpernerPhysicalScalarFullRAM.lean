import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarPipelineRAM
import Mathlib.Tactic

/-!
# Scalar preparation with the physical descriptor handoff retained

The original scalar and bitonic-schedule theorem exposes the final
sorter contract. This strengthened source proof also retains the
public dimension, PURIFY, corrected parallel, and root-array scalar
values that its internal derivation already computes. It is used by
the descriptor producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalScalarPipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerNumericBounds
open StrongSpernerPaperNumericSetupRAM
open StrongSpernerBitonicStepLimitRAM
open StrongSpernerLabelAndTotalCountsRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerBitonicTaskFuel
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q

theorem preparePaperScalars_full_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (σ : Env)
    (hB : 12 < B)
    (hK : paperCopyCount N M < B)
    (hDecoderBudget : 6 * (M + 1) ^ 2 < B)
    (hGatesB : gates < B)
    (hRawBase : N * unaryDecoderGates M < B)
    (hBoundaryBase :
      N * unaryDecoderGates M + gates < B)
    (hFourN : 4 * N < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + 4 * N < B)
    (hTwiceM : 2 * M < B)
    (hLevelB :
      Nat.clog 2 (paperCopyCount N M) < B)
    (hPowerB :
      2 ^ Nat.clog 2 (paperCopyCount N M) < B)
    (hCapacityB :
      sortNodes (Nat.clog 2
        (paperCopyCount N M)) < B)
    (hOutputB :
      (lowWords (paperCopyCount N M)).length + 1 < B)
    (hQTwice : 2 * paperPurifyGates N M < B)
    (hNMTwice : 2 * (N * M) < B)
    (hWireProduct :
      (N * M) * (2 * paperPurifyGates N M) < B)
    (hWireBasePrefix : 12 + 2 * (N * M) < B)
    (hBaseWires :
      baseWires N M (paperPurifyGates N M) < B)
    (hGateProduct :
      (N * M) * paperPurifyGates N M < B)
    (hGateBasePrefix : 11 + 2 * (N * M) < B)
    (hBaseGates :
      baseGates N M (paperPurifyGates N M) < B)
    (hBoolGates :
      paperCopyCount N M * C.correctedUnaryGates < B)
    (hBoolSlots :
      9 * (paperCopyCount N M *
        C.correctedUnaryGates) < B)
    (hLabelWires :
      C.labelStageWires (paperPurifyGates N M) < B)
    (hLabelGates :
      C.labelStageGates (paperPurifyGates N M) < B)
    (hFiveSteps :
      5 * paperSorterSteps (paperCopyCount N M) < B)
    (hSorterRows :
      N * (5 * paperSorterSteps
        (paperCopyCount N M)) < B)
    (hFinalWires :
      C.labelStageWires (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hFinalGates :
      C.labelStageGates (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hSourceN : σ.vars "source.N" = N)
    (hSourceM : σ.vars "source.M" = M)
    (hSourceG : σ.vars "source.gates" = gates)
    (hStackTagLength :
      (σ.arrs "schedule.stack.tag").length =
        sortNodes (Nat.clog 2
          (paperCopyCount N M)))
    (hStackLevelLength :
      (σ.arrs "schedule.stack.level").length =
        sortNodes (Nat.clog 2
          (paperCopyCount N M)))
    (hStackOffsetLength :
      (σ.arrs "schedule.stack.offset").length =
        sortNodes (Nat.clog 2
          (paperCopyCount N M)))
    (hLowLength :
      (σ.arrs "sorter.schedule.low").length =
        (lowWords (paperCopyCount N M)).length)
    (hHighLength :
      (σ.arrs "sorter.schedule.high").length =
        (highWords (paperCopyCount N M)).length)
    (hWireMapLength :
      (σ.arrs "sorter.wireMap").length =
        paperCopyCount N M)
    (hSelectedLength :
      (σ.arrs "feedback.selectedWire").length =
        N * M) :
    ∃ τ, Run B preparePaperScalars σ τ
        (scalarSetupCost N M) ∧
      SorterPrepared C hN hM
        (paperPurifyGates N M) τ ∧
      τ.vars "source.N" = N ∧
      τ.vars "source.M" = M ∧
      τ.vars "paper.nm" = N * M ∧
      τ.vars "paper.q" = paperPurifyGates N M ∧
      τ.vars "block.baseWires" =
        baseWires N M (paperPurifyGates N M) ∧
      τ.vars "base.gate.count" =
        baseGates N M (paperPurifyGates N M) ∧
      τ.vars "raw.gate.count" =
        paperCopyCount N M * C.correctedUnaryGates ∧
      τ.vars "block.slot.count" = 9 ∧
      τ.vars "unary.original.count" = gates := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hqK : q + 1 = K :=
    paperPurifyGates_add_one N M hN hM
  obtain ⟨hNB, hMB, hNM,
    hThreeNM, hStride⟩ :=
    paperCount_all_bounds B N M hN hM
      (by omega) hK
  obtain ⟨_, hOne, hSquare,
    hTwiceSquare, hThreshold,
    hExact, hBitCount, hBitBlock,
    hThresholdExact, hDecoder⟩ :=
    decoderCount_all_bounds B M
      (by omega) hDecoderBudget
  obtain ⟨υ, rNumeric,
    hNυ, hMυ, hGυ, hNMυ,
    hKυ, hqυ, hCopyυ, hCoordυ,
    hUnaryυ, hStrideυ, hFeedbackυ,
    hBitLimitυ, hBitCountυ,
    hExactBaseυ, hDecoderυ,
    hLabelCountυ⟩ :=
    setupPaperNumericCounts_run
      B N M gates σ (by omega)
      hN hM hNB hMB hNM
      hThreeNM hStride hK
      hOne hSquare hTwiceSquare
      hThreshold hExact hBitCount
      hBitBlock hThresholdExact
      hDecoder hSourceN hSourceM hSourceG
  have hInitialArrays : υ.arrs = σ.arrs :=
    rNumeric.frame_arrs_eqOn (by decide)
  have hTagυ :
      (υ.arrs "schedule.stack.tag").length =
        sortNodes (Nat.clog 2 K) := by
    rw [hInitialArrays]
    exact hStackTagLength
  have hLevelυ :
      (υ.arrs "schedule.stack.level").length =
        sortNodes (Nat.clog 2 K) := by
    rw [hInitialArrays]
    exact hStackLevelLength
  have hOffsetυ :
      (υ.arrs "schedule.stack.offset").length =
        sortNodes (Nat.clog 2 K) := by
    rw [hInitialArrays]
    exact hStackOffsetLength
  have hLowυ :
      (υ.arrs "sorter.schedule.low").length =
        (lowWords K).length := by
    rw [hInitialArrays]
    exact hLowLength
  have hHighυ :
      (υ.arrs "sorter.schedule.high").length =
        (highWords K).length := by
    rw [hInitialArrays]
    exact hHighLength
  obtain ⟨θ, rSchedule,
    hScheduleθ, hCopyθ, hStepsθ⟩ :=
    produceScheduleAndStepLimit_run
      B K υ hCopyυ (by omega) hK
      hLevelB hPowerB hCapacityB
      hOutputB hTagυ hLevelυ hOffsetυ
      hLowυ hHighυ
  have hNθ : θ.vars "source.N" = N := by
    rw [rSchedule.frame_var "source.N" (by decide)]
    exact hNυ
  have hMθ : θ.vars "source.M" = M := by
    rw [rSchedule.frame_var "source.M" (by decide)]
    exact hMυ
  have hGθ : θ.vars "source.gates" = gates := by
    rw [rSchedule.frame_var "source.gates" (by decide)]
    exact hGυ
  have hNMθ : θ.vars "paper.nm" = N * M := by
    rw [rSchedule.frame_var "paper.nm" (by decide)]
    exact hNMυ
  have hqθ : θ.vars "paper.q" = q := by
    rw [rSchedule.frame_var "paper.q" (by decide)]
    exact hqυ
  have hDecoderθ :
      θ.vars "unary.decoderGateCount" =
        unaryDecoderGates M := by
    rw [rSchedule.frame_var
      "unary.decoderGateCount" (by decide)]
    exact hDecoderυ
  have hCopyθq : θ.vars "sorter.copy.limit" = q + 1 := by
    simpa [hqK] using hCopyθ
  have hStepsθq : θ.vars "sorter.step.limit" =
      paperSorterSteps (q + 1) := by
    simpa [hqK] using hStepsθ
  have hqB : q < B := by omega
  have hStepsB : paperSorterSteps (q + 1) < B := by
    have hLength := (scheduleLengths K).1
    have hStepsK : paperSorterSteps K < B := by
      rw [hLength] at hOutputB
      omega
    simpa [hqK] using hStepsK
  obtain ⟨τ, rCounts,
    hOriginalτ, hRawBaseτ,
    hBoundaryτ, hSorterRawτ,
    hCorrectedτ, hLabelBaseτ,
    hOldτ, hFiveτ,
    hWiresτ, hGatesτ,
    hCountτ, hSlotτ, hZeroτ,
    hBlockSlotτ, hBaseCountτ,
    hRawCountτ, hBlockBaseτ⟩ :=
    setupLabelAndTotalCounts_run
      C q θ hB hNB hMB hGatesB
      hDecoder hRawBase hBoundaryBase
      hFourN hCorrected hTwiceM
      hNM hqB (by simpa [hqK] using hK)
      hStepsB
      hQTwice hNMTwice
      hWireProduct hWireBasePrefix
      hBaseWires hGateProduct
      hGateBasePrefix hBaseGates
      (by simpa [hqK] using hBoolGates)
      (by simpa [hqK] using hBoolSlots)
      hLabelWires hLabelGates
      (by simpa [hqK] using hFiveSteps)
      (by simpa [hqK] using hSorterRows)
      (by simpa [hqK] using hFinalWires)
      (by simpa [hqK] using hFinalGates)
      hNθ hMθ hGθ hNMθ hqθ
      hCopyθq hDecoderθ hStepsθq
  have rAll : Run B preparePaperScalars σ τ
      (scalarSetupCost N M) := by
    simpa only [preparePaperScalars, scalarSetupCost, K, Nat.add_assoc] using
      rNumeric.seq (rSchedule.seq rCounts)
  have hScheduleτ : ScheduleArrays K τ := by
    rcases hScheduleθ with ⟨hLowθ, hHighθ⟩
    constructor
    · rw [rCounts.frame_arr
        "sorter.schedule.low" (by decide)]
      exact hLowθ
    · rw [rCounts.frame_arr
        "sorter.schedule.high" (by decide)]
      exact hHighθ
  have hWireMapτ :
      (τ.arrs "sorter.wireMap").length = K := by
    rw [rAll.frame_arr
      "sorter.wireMap" (by decide)]
    exact hWireMapLength
  have hSelectedτ :
      (τ.arrs "feedback.selectedWire").length =
        N * M := by
    rw [rAll.frame_arr
      "feedback.selectedWire" (by decide)]
    exact hSelectedLength
  have rLater := rSchedule.seq rCounts
  have hCoordτ : τ.vars "sorter.coordinate.limit" = N := by
    rw [rLater.frame_var
      "sorter.coordinate.limit" (by decide)]
    exact hCoordυ
  have hCopyτ : τ.vars "sorter.copy.limit" = K := by
    rw [rCounts.frame_var
      "sorter.copy.limit" (by decide)]
    exact hCopyθ
  have hStepsτ : τ.vars "sorter.step.limit" =
      paperSorterSteps K := by
    rw [rCounts.frame_var
      "sorter.step.limit" (by decide)]
    exact hStepsθ
  have hUnaryτ : τ.vars "feedback.unary.limit" = M := by
    rw [rLater.frame_var
      "feedback.unary.limit" (by decide)]
    exact hUnaryυ
  have hStrideτ : τ.vars "feedback.sampleStride" =
      2 * N * M := by
    rw [rLater.frame_var
      "feedback.sampleStride" (by decide)]
    exact hStrideυ
  have hFeedbackτ : τ.vars "feedback.i.limit" =
      N * M := by
    rw [rLater.frame_var
      "feedback.i.limit" (by decide)]
    exact hFeedbackυ
  have hPrep : SorterPrepared C hN hM q τ := by
    refine ⟨hCoordτ, hSorterRawτ,
      hOldτ, ?_, hCorrectedτ,
      ?_, ?_, ?_, hSlotτ,
      hZeroτ, ?_, ?_, hUnaryτ,
      hStrideτ, hSelectedτ,
      hFeedbackτ, hWiresτ,
      hGatesτ, hCountτ⟩
    · simpa [hqK] using hFiveτ
    · exact hLabelBaseτ
    · simpa [hqK] using hCopyτ
    · simpa [hqK] using hStepsτ
    · simpa [hqK] using hWireMapτ
    · simpa [hqK] using hScheduleτ
  have hSourceNτ : τ.vars "source.N" = N := by
    rw [rCounts.frame_var "source.N" (by decide)]
    exact hNθ
  have hSourceMτ : τ.vars "source.M" = M := by
    rw [rCounts.frame_var "source.M" (by decide)]
    exact hMθ
  have hPaperNMτ : τ.vars "paper.nm" = N * M := by
    rw [rCounts.frame_var "paper.nm" (by decide)]
    exact hNMθ
  have hPaperQτ : τ.vars "paper.q" = q := by
    rw [rCounts.frame_var "paper.q" (by decide)]
    exact hqθ
  refine ⟨τ, rAll, hPrep,
    hSourceNτ, hSourceMτ,
    hPaperNMτ, hPaperQτ,
    hBlockBaseτ, hBaseCountτ, ?_,
    hBlockSlotτ, hOriginalτ⟩
  simpa [hqK] using hRawCountτ


end StrongSpernerPhysicalScalarPipelineRAM
end FairDivision.FE.Hardness
