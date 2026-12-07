import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCaptureAllRAM
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackOverwriteTableRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitWordWriterRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableRestrictedSource
import Mathlib.Tactic

/-!
# Physical raw paper feedback-circuit word

The source writer now has one fixed command from the prepared label
prefix and checked bitonic schedule arrays through all comparator
descriptors, sampled-wire capture, companion-gate replacements, and
public raw Pure-Circuit serialization. Fanout closure is the following
separate word-transform stage.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalRawWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterCaptureAllRAM
open StrongSpernerFeedbackOverwriteTableRAM
open StrongSpernerCircuitWordWriterRAM
open StrongSpernerFeedbackNumeric
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterStepLoadRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerSorterNumericAddresses
open StrongSpernerGateDescriptorRAM
open StrongSpernerGateWordWriterRAM LiteralBitEmitterRAM

/-- Sorter, feedback, and raw word serialization use one fixed RAM
command for every accepted public StrongSperner circuit. -/
def emitPaperRawWord : Com :=
  .seq emitAllSorterCaptured
    (.seq overwriteAllFeedbackGates
      emitPureCircuitWord)

/-- Exact raw paper source word from physically prepared input banks.
The final fanout transform consumes this raw word. -/
theorem emitPaperRawWord_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hB : 13 < B)
    (hNB : N < B)
    (hMB : M < B)
    (hNM : N * M < B)
    (hK : paperCopyCount N M < B)
    (hsteps : paperSorterSteps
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
    let D := strongSpernerPaperCircuitFin
      C hN hM
    let n := C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5
    let G := C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5
    Spec B
      (fun σ =>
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
        (σ.arrs "sorter.wireMap").length =
          q + 1 ∧
        ScheduleArrays (q + 1) σ ∧
        σ.vars "source.gate.i" =
          C.labelStageGates q ∧
        DescriptorPrefixes
          (freePurifyStrongSpernerSorterCircuit
            C hM q)
          (C.labelStageGates q) σ ∧
        σ.vars "feedback.unary.limit" = M ∧
        σ.vars "feedback.sampleStride" =
          2 * N * M ∧
        (σ.arrs "feedback.selectedWire").length =
          N * M ∧
        σ.vars "feedback.i.limit" = N * M ∧
        σ.vars "source.wires" = n ∧
        σ.vars "source.gates" = G ∧
        σ.vars "source.gate.count" = G)
      emitPaperRawWord
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (strongSpernerRawPaperSourceBits
            C hN hM) ∧
        GateDescriptorArrays D τ ∧
        τ.vars "source.wires" = n ∧
        τ.vars "source.gates" = G ∧
        τ.vars "source.gate.count" = G)
      ((2 + ((14 + ((21 + 4 + 4) * (q + 1) + 6) +
        ((6 + 6 + 22 +
          ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
          paperSorterSteps (q + 1) + 6) +
        ((18 + 4 + 4 + 4) * M + 6) + 4 + 4) *
        N + 6)) +
        ((41 + 4 + 4) * (N * M) + 6) +
        ((40 * n.size + 24) +
          (40 * G.size + 24) +
          ((26 + gateWriterBudget n) * G + 6))) := by
  dsimp
  intro σ ⟨hcoordσ, hrawσ,
    holdσ, hfiveσ,
    hcorrectedσ, hlabelσ,
    hcopyσ, hstepσ, hslotσ,
    hzeroσ, hmaplenσ,
    hschedσ, hcursorσ,
    hprefixσ, hunaryσ,
    hstrideσ, hselectedLenσ,
    hfeedbackLimitσ,
    hwiresσ, hgatesσ,
    hgateCountσ⟩
  let q := paperPurifyGates N M
  let D := strongSpernerPaperCircuitFin
    C hN hM
  let n := C.labelStageWires q +
    (N * paperSorterSteps (q + 1)) * 5
  let G := C.labelStageGates q +
    (N * paperSorterSteps (q + 1)) * 5
  have hq : paperPurifyGates N M + 1 =
      paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  obtain ⟨υ, rSorter,
    hPrelimυ, hSelectedυ,
    _, _, hinυ, houtυ⟩ :=
    (emitAllSorterCaptured_spec
      C hN hM (by omega : 9 < B)
      hNB hMB hNM hK hsteps
      hOldWires hFinalWires
      hFinalGates hRawBase
      hFiveSteps hCoordinateBounds)
      σ ⟨hcoordσ, hrawσ,
        holdσ, hfiveσ,
        hcorrectedσ, hlabelσ,
        hcopyσ, hstepσ, hslotσ,
        hzeroσ, hmaplenσ,
        hschedσ, hcursorσ,
        hprefixσ, hunaryσ,
        hstrideσ, hselectedLenσ⟩
  have hFeedbackLimitυ :
      υ.vars "feedback.i.limit" =
        N * M := by
    rw [rSorter.frame_var
      "feedback.i.limit" (by decide)]
    exact hfeedbackLimitσ
  obtain ⟨θ, rFeedback,
    hFinalθ, _, _,
    hinθ, houtθ⟩ :=
    (overwriteAllFeedbackGates_spec
      C hM (paperFeedbackRank
        N M hN hM)
      hB hNM
      (by simpa only [q, hq] using hFinalWires)
      (by simpa only [q, hq] using hFinalGates))
      υ ⟨hFeedbackLimitυ,
        hSelectedυ, hPrelimυ⟩
  have hWiresθ :
      θ.vars "source.wires" = n := by
    have r := rSorter.seq rFeedback
    rw [r.frame_var
      "source.wires" (by decide)]
    exact hwiresσ
  have hGatesθ :
      θ.vars "source.gates" = G := by
    have r := rSorter.seq rFeedback
    rw [r.frame_var
      "source.gates" (by decide)]
    exact hgatesσ
  have hCountθ :
      θ.vars "source.gate.count" = G := by
    have r := rSorter.seq rFeedback
    rw [r.frame_var
      "source.gate.count" (by decide)]
    exact hgateCountσ
  obtain ⟨τ, rWord, houtWord⟩ :=
    (emitPureCircuitWord_spec D
      (by omega : 3 < B)
      (by simpa only [n, q, hq] using
        hFinalWires)
      (by simpa only [G, q, hq] using
        hFinalGates))
      θ ⟨hWiresθ, hGatesθ,
        hCountθ, hFinalθ⟩
  have hOutput : τ.out = σ.out ++ bitWords (pureCircuitBits D) :=
    houtWord.trans (congrArg (fun out => out ++ bitWords (pureCircuitBits D)) (houtθ.trans houtυ))
  refine ⟨τ,
    by simpa only [emitPaperRawWord,
      Nat.add_assoc] using
        rSorter.seq
          (rFeedback.seq rWord),
    hOutput, ?_, ?_, ?_, ?_⟩
  · have hArrays : τ.arrs = θ.arrs := rWord.frame_arrs_eqOn (by decide)
    have hFinal : GateDescriptorArrays D θ := hFinalθ
    change GateDescriptorArrays D τ
    simpa only [GateDescriptorArrays, hArrays] using hFinal
  · rw [rWord.frame_var "source.wires" (by decide)]
    exact hWiresθ
  · rw [rWord.frame_var "source.gates" (by decide)]
    exact hGatesθ
  · rw [rWord.frame_var "source.gate.count" (by decide)]
    exact hCountθ

end StrongSpernerPhysicalRawWordRAM
end FairDivision.FE.Hardness
