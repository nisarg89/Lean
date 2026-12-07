import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerCoreRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerNumericBounds
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarRootReadyRAM
import Mathlib.Tactic

/-!
# Initializing every answer scalar from parsed public dimensions

Only the small numeric count programs are needed for answer extraction.
The answer machine does not regenerate the bitonic schedule or any
source descriptor bank. It computes the direct chain and label-address
scalars and obtains the assignment length from its public bit-length
header.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerScalarSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerAnswerCoreRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerNumericBounds
open StrongSpernerPaperNumericSetupRAM
open StrongSpernerCorrectedLabelScalarSetupRAM
open StrongSpernerPhysicalScalarRootReadyRAM


def finishAnswerScalars : Com :=
  .seq (.assign "copy.copy.count" (.var "paper.copyCount"))
    (.seq (.assign "copy.q" (.var "paper.q"))
      (.seq (.assign "copy.input.count" (.var "paper.nm"))
        (.seq (.assign "copy.rootBase" (.add (.lit 12) (.mul (.lit 2) (.var "paper.nm"))))
          (.seq (.assign "copy.pairWidth" (.mul (.lit 2) (.var "copy.q")))
            (.seq (.assign "copy.lastPort" (.sub (.var "copy.pairWidth") (.lit 1)))
              (.seq (.assign "block.baseWires"
                  (.add (.var "copy.rootBase") (.mul (.var "paper.nm") (.var "copy.pairWidth"))))
                (.seq (.assign "answer.witness.count" (.add (.var "source.N") (.var "source.N")))
                  (.assign "answer.wires" (.div (.var "answer.bitLength") (.lit 2))))))))))

/-- Fixed arithmetic leaves every bank and tape unchanged. -/
theorem finishAnswerScalars_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (h : ScalarPreparationWordBounds C B)
    (hWitness : N + N < B)
    (hAnswer : 2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B) :
    Spec B
      (fun σ => σ.vars "source.N" = N ∧ σ.vars "source.M" = M ∧
        σ.vars "paper.nm" = N * M ∧ σ.vars "paper.copyCount" = paperCopyCount N M ∧
        σ.vars "paper.q" = paperPurifyGates N M ∧
        σ.vars "sorter.correctedGates" = C.correctedUnaryGates ∧
        σ.vars "sorter.rawGateBase" = N * unaryDecoderGates M + gates ∧
        σ.vars "answer.bitLength" = 2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount)
      finishAnswerScalars
      (fun σ τ => AnswerScalars C hN hM τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      40 := by
  intro σ ⟨hNσ, hMσ, hNMσ, hKσ, hQσ, hCorrσ, hRawσ, hLengthσ⟩
  have hQ : paperPurifyGates N M < B := by
    have hqK := paperPurifyGates_add_one N M hN hM
    have hk := h.copies
    omega
  have hNM : N * M < B := by have hh := h.twiceUnaryInputs; omega
  have hN' : N < B := by omega
  have hM' : M < B := by
    have hMN : M ≤ N * M := by nlinarith
    omega
  have hKBound := h.copies
  have hTwelve : 12 < B := (show 12 < 13 by decide).trans h.wordThirteen
  have hTwiceInputs := h.twiceUnaryInputs
  have hRootPrefix := h.rootWirePrefix
  have hWidth := h.twicePurify
  have hProduct := h.wireProduct
  have hRootWires := h.rootWires
  have hQpos : 0 < paperPurifyGates N M := by
    have hNM' : 2 ≤ N * M := by nlinarith
    have hK : 12 ≤ paperCopyCount N M := by dsimp [paperCopyCount]; nlinarith
    dsimp [paperPurifyGates]
    omega
  have hLast : 2 * (paperPurifyGates N M - 1) + 1 = 2 * paperPurifyGates N M - 1 := by
    omega
  have hClosed : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B := by omega
  dsimp [finishAnswerScalars]
  run_vcg
  all_goals simp_all [AnswerScalars, labelBoolWireBase, Nat.mul_comm] <;> omega


def setupAnswerScalars : Com :=
  .seq setupPaperNumericCounts (.seq setupCorrectedLabelScalars finishAnswerScalars)


def answerScalarSetupCost (M : ℕ) : ℕ := 12 * Nat.size M + 150

/-- Every scalar of the answer core is physically computed from the
three parsed source dimensions and the public answer-length header. -/
theorem setupAnswerScalars_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (h : ScalarPreparationWordBounds C B)
    (hWitness : N + N < B)
    (hAnswer : 2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B) :
    Spec B
      (fun σ => σ.vars "source.N" = N ∧ σ.vars "source.M" = M ∧
        σ.vars "source.gates" = gates ∧
        σ.vars "answer.bitLength" = 2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount)
      setupAnswerScalars
      (fun σ τ => AnswerScalars C hN hM τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (answerScalarSetupCost M) := by
  intro σ ⟨hNσ, hMσ, hGσ, hLengthσ⟩
  have hc := paperCount_all_bounds B N M hN hM (by have hh := h.wordThirteen; omega) h.copies
  have hd := decoderCount_all_bounds B M (by have hh := h.wordThirteen; omega) h.decoder
  obtain ⟨υ, rNumeric, hNυ, hMυ, hGυ, hNMυ, hKυ, hQυ, _, _, _, _, _, _, _, _, hDυ, _⟩ :=
    setupPaperNumericCounts_run B N M gates σ
      (by have hh := h.wordThirteen; omega) hN hM hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2 h.copies hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
      hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2 hNσ hMσ hGσ
  obtain ⟨θ, rLabel, _, _, hRawθ, hCorrectedθ, _⟩ :=
    (setupCorrectedLabelScalars_spec B N M gates
      (by have hh := h.wordThirteen; omega) hc.1 hc.2.1 h.gates hd.2.2.2.2.2.2.2.2.2
      h.rawBase h.boundaryBase h.fourN h.corrected h.twiceM) υ ⟨hNυ, hMυ, hGυ, hDυ⟩
  have hNθ : θ.vars "source.N" = N := by
    rw [rLabel.frame_var "source.N" (by decide)]; exact hNυ
  have hMθ : θ.vars "source.M" = M := by
    rw [rLabel.frame_var "source.M" (by decide)]; exact hMυ
  have hNMθ : θ.vars "paper.nm" = N * M := by
    rw [rLabel.frame_var "paper.nm" (by decide)]; exact hNMυ
  have hKθ : θ.vars "paper.copyCount" = paperCopyCount N M := by
    rw [rLabel.frame_var "paper.copyCount" (by decide)]; exact hKυ
  have hQθ : θ.vars "paper.q" = paperPurifyGates N M := by
    rw [rLabel.frame_var "paper.q" (by decide)]; exact hQυ
  have hCorrected' : θ.vars "sorter.correctedGates" = C.correctedUnaryGates := by
    simpa [StrongSpernerCircuit.correctedUnaryGates, StrongSpernerCircuit.unaryRawGates]
      using hCorrectedθ
  have rFirst := rNumeric.seq rLabel
  have hLengthθ : θ.vars "answer.bitLength" =
      2 * (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount := by
    rw [rFirst.frame_var "answer.bitLength" (by decide)]; exact hLengthσ
  obtain ⟨τ, rFinish, hScalars, hArrays, hInput, hOutput⟩ :=
    (finishAnswerScalars_spec C hN hM h hWitness hAnswer) θ
      ⟨hNθ, hMθ, hNMθ, hKθ, hQθ, hCorrected', hRawθ, hLengthθ⟩
  refine ⟨τ, ?_, hScalars, ?_, ?_, ?_⟩
  · exact (rNumeric.seq (rLabel.seq rFinish)).mono (by unfold answerScalarSetupCost; omega)
  · rw [hArrays]
    exact rFirst.frame_arrs_eqOn (by decide)
  · rw [hInput]
    exact rFirst.frame_inp (by decide)
  · rw [hOutput]
    exact rFirst.out_eq (by decide)

end StrongSpernerAnswerScalarSetupRAM
end FairDivision.FE.Hardness
