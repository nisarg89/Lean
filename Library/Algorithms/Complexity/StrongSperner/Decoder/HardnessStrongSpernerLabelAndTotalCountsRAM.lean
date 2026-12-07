import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperTotalCountsRAM
import Mathlib.Tactic

/-!
# Corrected-label scalars through final paper-source totals

This composition retains the original gate count in
`unary.original.count` before `source.gates` is overwritten by the
final Pure-Circuit gate count. The output of the two actual fixed RAM
programs supplies the scalar part of the prepared paper-word writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerLabelAndTotalCountsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedLabelScalarSetupRAM
open StrongSpernerPaperTotalCountsRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q

def setupLabelAndTotalCounts : Com :=
  .seq setupCorrectedLabelScalars setupPaperTotalCounts

theorem setupLabelAndTotalCounts_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (σ : Env)
    (hB : 12 < B)
    (hNB : N < B) (hMB : M < B)
    (hGatesB : gates < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hRawBase : N * unaryDecoderGates M < B)
    (hBoundaryBase :
      N * unaryDecoderGates M + gates < B)
    (hFourN : 4 * N < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + 4 * N < B)
    (hTwiceM : 2 * M < B)
    (hNM : N * M < B)
    (hq : q < B) (hK : q + 1 < B)
    (hSteps : paperSorterSteps (q + 1) < B)
    (hQTwice : 2 * q < B)
    (hNMTwice : 2 * (N * M) < B)
    (hWireProduct : (N * M) * (2 * q) < B)
    (hWireBasePrefix : 12 + 2 * (N * M) < B)
    (hBaseWires : baseWires N M q < B)
    (hGateProduct : (N * M) * q < B)
    (hGateBasePrefix : 11 + 2 * (N * M) < B)
    (hBaseGates : baseGates N M q < B)
    (hBoolGates : (q + 1) * C.correctedUnaryGates < B)
    (hBoolSlots :
      9 * ((q + 1) * C.correctedUnaryGates) < B)
    (hLabelWires : C.labelStageWires q < B)
    (hLabelGates : C.labelStageGates q < B)
    (hFiveSteps : 5 * paperSorterSteps (q + 1) < B)
    (hSorterRows :
      N * (5 * paperSorterSteps (q + 1)) < B)
    (hFinalWires :
      C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hFinalGates :
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 < B)
    (hSourceN : σ.vars "source.N" = N)
    (hSourceM : σ.vars "source.M" = M)
    (hSourceG : σ.vars "source.gates" = gates)
    (hNMσ : σ.vars "paper.nm" = N * M)
    (hqσ : σ.vars "paper.q" = q)
    (hKσ : σ.vars "sorter.copy.limit" = q + 1)
    (hDecoderσ : σ.vars "unary.decoderGateCount" =
      unaryDecoderGates M)
    (hStepsσ : σ.vars "sorter.step.limit" =
      paperSorterSteps (q + 1)) :
    ∃ τ, Run B setupLabelAndTotalCounts σ τ 106 ∧
      τ.vars "unary.original.count" = gates ∧
      τ.vars "unary.rawBase" =
        N * unaryDecoderGates M ∧
      τ.vars "unary.boundary.rawGateBase" =
        N * unaryDecoderGates M + gates ∧
      τ.vars "sorter.rawGateBase" =
        N * unaryDecoderGates M + gates ∧
      τ.vars "sorter.correctedGates" =
        C.correctedUnaryGates ∧
      τ.vars "sorter.labelBase" =
        baseWires N M q ∧
      τ.vars "sorter.oldWires" =
        C.labelStageWires q ∧
      τ.vars "sorter.fiveSteps" =
        5 * paperSorterSteps (q + 1) ∧
      τ.vars "source.wires" =
        C.labelStageWires q +
          (N * paperSorterSteps (q + 1)) * 5 ∧
      τ.vars "source.gates" =
        C.labelStageGates q +
          (N * paperSorterSteps (q + 1)) * 5 ∧
      τ.vars "source.gate.count" =
        C.labelStageGates q +
          (N * paperSorterSteps (q + 1)) * 5 ∧
      τ.vars "sorter.slot.limit" = 5 ∧
      τ.vars "sorter.zero" = 0 ∧
      τ.vars "block.slot.count" = 9 ∧
      τ.vars "base.gate.count" =
        baseGates N M q ∧
      τ.vars "raw.gate.count" =
        (q + 1) * C.correctedUnaryGates ∧
      τ.vars "block.baseWires" = baseWires N M q := by
  obtain ⟨υ, rLabel,
    hRawυ, hBoundaryυ,
    hSorterRawυ, hCorrectedυ,
    hOriginalυ, hParallelυ,
    hLabelInputυ, hBoundaryCoordυ,
    hBoundarySlotυ, hTwiceυ,
    hInputOffsetυ, hGateOffsetυ⟩ :=
    (setupCorrectedLabelScalars_spec
      B N M gates (by omega)
      hNB hMB hGatesB hDecoderB
      hRawBase hBoundaryBase hFourN
      hCorrected hTwiceM)
      σ ⟨hSourceN, hSourceM,
        hSourceG, hDecoderσ⟩
  have hCorrectedC : υ.vars "sorter.correctedGates" =
      C.correctedUnaryGates := by
    simpa [StrongSpernerCircuit.correctedUnaryGates,
      StrongSpernerCircuit.unaryRawGates,
      Nat.mul_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]
      using hCorrectedυ
  have hSourceNυ : υ.vars "source.N" = N := by
    rw [rLabel.frame_var "source.N" (by decide)]
    exact hSourceN
  have hNMυ : υ.vars "paper.nm" = N * M := by
    rw [rLabel.frame_var "paper.nm" (by decide)]
    exact hNMσ
  have hqυ : υ.vars "paper.q" = q := by
    rw [rLabel.frame_var "paper.q" (by decide)]
    exact hqσ
  have hKυ : υ.vars "sorter.copy.limit" = q + 1 := by
    rw [rLabel.frame_var
      "sorter.copy.limit" (by decide)]
    exact hKσ
  have hStepsυ : υ.vars "sorter.step.limit" =
      paperSorterSteps (q + 1) := by
    rw [rLabel.frame_var
      "sorter.step.limit" (by decide)]
    exact hStepsσ
  obtain ⟨τ, rTotal,
    hLabelBaseτ, hBlockBaseτ,
    hBaseGatesτ, hBaseCountτ,
    hBoolGatesτ, hRawCountτ,
    hOldWiresτ, hFiveStepsτ,
    hWiresτ, hGatesτ, hGateCountτ,
    hBlockSlotτ, hSlotτ, hZeroτ⟩ :=
    (setupPaperTotalCounts_spec
      C q hB hNB hNM hq hK
      (by simpa [StrongSpernerCircuit.correctedUnaryGates,
        StrongSpernerCircuit.unaryRawGates,
        Nat.add_assoc, Nat.mul_comm] using hCorrected)
      hSteps hQTwice hNMTwice
      hWireProduct hWireBasePrefix
      hBaseWires hGateProduct
      hGateBasePrefix hBaseGates
      hBoolGates hBoolSlots
      hLabelWires hLabelGates
      hFiveSteps hSorterRows
      hFinalWires hFinalGates)
      υ ⟨hSourceNυ, hNMυ, hqυ,
        hKυ, hCorrectedC, hStepsυ⟩
  have hFrame
      (name : String)
      (hName : name ∉ setupPaperTotalCounts.wvars) :
      τ.vars name = υ.vars name :=
    rTotal.frame_var name hName
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, hLabelBaseτ, hOldWiresτ,
    hFiveStepsτ, hWiresτ, hGatesτ,
    hGateCountτ, hSlotτ, hZeroτ,
    hBlockSlotτ, hBaseCountτ,
    hRawCountτ, hBlockBaseτ⟩
  · simpa [setupLabelAndTotalCounts]
      using rLabel.seq rTotal
  · rw [hFrame "unary.original.count" (by decide)]
    exact hOriginalυ
  · rw [hFrame "unary.rawBase" (by decide)]
    exact hRawυ
  · rw [hFrame "unary.boundary.rawGateBase"
      (by decide)]
    exact hBoundaryυ
  · rw [hFrame "sorter.rawGateBase" (by decide)]
    exact hSorterRawυ
  · rw [hFrame "sorter.correctedGates"
      (by decide)]
    exact hCorrectedC

end StrongSpernerLabelAndTotalCountsRAM
end FairDivision.FE.Hardness
