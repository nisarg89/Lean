import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerRotatedReadySorterFrameRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerRootMapWordBounds
import Mathlib.Tactic

/-!
# Concrete physical root, copied map, and raw paper-source word

The fixed root/map/constants command is followed by the existing
preliminary, sorter, feedback, and raw word writer. The result is the
exact computable paper circuit word, with the sum of the two explicit
RAM costs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalRootToRawWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRotatedReadyPipelineRAM
open StrongSpernerRotatedReadySorterFrameRAM
open StrongSpernerPhysicalRootBankRAM
open StrongSpernerPaperSorterPrefixPhysicalRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterNumericAddresses
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerGateWordWriterRAM LiteralBitEmitterRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) +
    (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) +
    (N * M) * q

def produceRotatedRootAndRawWord : Com :=
  .seq produceRotatedBaseInputReady
    producePreparedPaperRawWord

/-- Complete physical post-scalar source writer. Its input includes
the already populated corrected parallel table and the prepared
sorter schedule, whose physical producers are composed separately. -/
theorem produceRotatedRootAndRawWord_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hRoot : RootBankWordBounds N M
      (paperPurifyGates N M) B)
    (hMap : InputMapWordBounds N M
      (paperPurifyGates N M) B)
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
        RotatedBaseInputReady C hM q σ ∧
        SorterPrepared C hN hM q σ ∧
        DescriptorPrefixes
          (freePurifyStrongSpernerSorterCircuit
            C hM q) 0 σ)
      produceRotatedRootAndRawWord
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (strongSpernerRawPaperSourceBits
            C hN hM) ∧
        StrongSpernerGateDescriptorRAM.GateDescriptorArrays
          (strongSpernerPaperCircuitFin C hN hM) τ ∧
        τ.vars "source.wires" = n ∧
        τ.vars "source.gates" = G ∧
        τ.vars "source.gate.count" = G)
      (((16 +
        ((32 * 11 + 2) +
          ((12 + 4 + 64 + 4 + 4 + 4) *
            (N * M) + 6) +
          ((12 + ((53 + 8 + 4) * q + 6) +
            4 + 4) * (N * M) + 6))) +
        (26 +
          (((35 * (N * M) + 6 + 4) + 4) *
            (q + 1) + 6)) + 4) +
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
            ((26 + gateWriterBudget n) * G + 6)))))) := by
  dsimp
  intro σ ⟨hReadyσ, hSorterσ, hEmptyσ⟩
  let q := paperPurifyGates N M
  obtain ⟨υ, rReady, hReadyυ,
    hinReady, houtReady⟩ :=
    (produceRotatedBaseInputReady_spec
      C hM q hRoot hMap) σ hReadyσ
  have hSorterυ : SorterPrepared
      C hN hM q υ :=
    sorterPrepared_frame C hN hM q
      rReady hSorterσ
  have hEmptyυ : DescriptorPrefixes
      (freePurifyStrongSpernerSorterCircuit
        C hM q) 0 υ :=
    finalSorterPrefix_frame C hM q
      rReady hEmptyσ
  obtain ⟨τ, rRaw, hOutτ, hRawArrays, hRawWires, hRawGates, hRawCount⟩ :=
    (producePreparedPaperRawWord_spec
      C hN hM hB hBaseGatesB
      hinputs hgates hwhole hwires
      hPrelimGatesB hNB hMB hNM hK
      hsteps hOldWires hFinalWires
      hFinalGates hRawBase hFiveSteps
      hCoordinateBounds)
      υ ⟨hReadyυ, hEmptyυ, hSorterυ⟩
  exact ⟨τ, rReady.seq rRaw,
    hOutτ.trans (congrArg (fun out => out ++ bitWords (strongSpernerRawPaperSourceBits C hN hM)) houtReady),
    hRawArrays, hRawWires, hRawGates, hRawCount⟩

end StrongSpernerPhysicalRootToRawWordRAM
end FairDivision.FE.Hardness
