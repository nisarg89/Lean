import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerSignHitTableRAM
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPointRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Selecting and serializing one manuscript sign witness physically

The actual sign-hit construction and first-match scan choose the
copy. Its M-digit coordinate counts are then read from the original
assignment and serialized by the fixed point writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerSignPointRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerGoodTableRAM
open StrongSpernerAnswerPurityRAM
open StrongSpernerAnswerLabelMeaning
open StrongSpernerAnswerSignHitRowRAM
open StrongSpernerAnswerSignHitTableRAM
open StrongSpernerAnswerPointRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerRootMapWordBounds
open FairDivision.FE.RAMArrayLengthPreservation

/-- All scalar and physical input banks shared by the complete
answer traversal. Every semantic bank here has a physical producer. -/
def AnswerReady {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (σ : Env) : Prop :=
  GoodTableReady C hN hM value σ ∧
  σ.vars "source.N" = N ∧ σ.vars "source.M" = M ∧
  σ.vars "block.baseWires" = labelBoolWireBase N M (paperPurifyGates N M) ∧
  σ.vars "sorter.correctedGates" = C.correctedUnaryGates ∧
  σ.vars "sorter.rawGateBase" = N * unaryDecoderGates M + gates ∧
  σ.arrs "answer.goodCopies" = goodCopyWords C hN hM value ∧
  (σ.arrs "sign.hits").length = paperCopyCount N M

/-- The deterministic copy chosen for one coordinate and sign. -/
def selectedCopy {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (coordinate : Fin N) (sign : Bool) : Fin (paperCopyCount N M) :=
  (C.promisedLabel hM).firstGoodSignCopy (paperCopyCount_pos N M hN hM)
    (unaryPoint hM (C.paperSelectionCopiesFin hN hM
      (C.restrictedPaperRawValueFin hN hM value)))
    (C.paperSelectionGoodFin hN hM (C.restrictedPaperRawValueFin hN hM value))
    coordinate sign


def emitSignPoint : Com :=
  .seq selectGoodSignCopy
    (.seq (.assign "answer.copy" (.var "sign.best")) emitSelectedPoint)

/-- Exact output of one full sign-witness computation. -/
theorem emitSignPoint_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (coordinate : Fin N) (sign : Bool)
    (hB : 13 < B) (hCopies : paperCopyCount N M < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => AnswerReady C hN hM value σ ∧
        σ.vars "sign.coordinate" = coordinate.val ∧ σ.vars "sign.sign" = bitWord sign ∧
        σ.vars "sign.count" = paperCopyCount N M)
      emitSignPoint
      (fun σ τ => τ.out = σ.out ++ bitWords (strongSpernerPointBits M N
          (unaryPoint hM (C.paperSelectionCopiesFin hN hM
            (C.restrictedPaperRawValueFin hN hM value))
            (selectedCopy C hN hM value coordinate sign))) ∧
        AnswerReady C hN hM value τ ∧ τ.inp = σ.inp)
      (76 * paperCopyCount N M + (100 * M + 48) * N + 24) := by
  intro σ ⟨hReady, hCoordinate, hSign, hCount⟩
  rcases hReady with ⟨hGoodReady, hNσ, hMσ, hBase, hCorrectedσ, hRaw, hGoodArray, hHitLength⟩
  let copy := selectedCopy C hN hM value coordinate sign
  have hSignReady : SignReadReady C hN hM value coordinate sign σ :=
    ⟨hBase, hCorrectedσ, hRaw, hCoordinate, hSign, hCount,
      hGoodReady.2.2.2.2.2.2, hGoodArray⟩
  obtain ⟨υ, rSelect, hSelected, hSignReadyυ, hInputυ, hOutputυ⟩ :=
    (selectGoodSignCopy_exact_spec C hN hM value hValue coordinate sign
      hB hCopies hCorrected hWires) σ ⟨hSignReady, hHitLength⟩
  have hCopy : υ.vars "sign.best" = copy.val := hSelected
  have hCopyBound : υ.vars "sign.best" < B := by
    rw [hCopy]
    exact copy.isLt.trans hCopies
  have eCopy : (Expr.var "sign.best").evalB B υ = some copy.val :=
    evalB_var_iff.mpr ⟨hCopy.symm, hCopyBound⟩
  let θ := υ.setVar "answer.copy" copy.val
  have rCopy : Run B (.assign "answer.copy" (.var "sign.best")) υ θ 2 := by
    simpa [θ, Expr.size] using Run.assign eCopy
  have hReadReady : CopyReadReady C hN hM value copy θ := by
    rcases hGoodReady with ⟨hk, hq, hr, hw, hl, hn, ha⟩
    refine ⟨by simp [θ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [θ, Env.setVar, if_neg (by decide : "copy.q" ≠ "answer.copy")]
      rw [rSelect.frame_var "copy.q" (by decide)]; exact hq
    · simp only [θ, Env.setVar, if_neg (by decide : "copy.rootBase" ≠ "answer.copy")]
      rw [rSelect.frame_var "copy.rootBase" (by decide)]; exact hr
    · simp only [θ, Env.setVar, if_neg (by decide : "copy.pairWidth" ≠ "answer.copy")]
      rw [rSelect.frame_var "copy.pairWidth" (by decide)]; exact hw
    · simp only [θ, Env.setVar, if_neg (by decide : "copy.lastPort" ≠ "answer.copy")]
      rw [rSelect.frame_var "copy.lastPort" (by decide)]; exact hl
    · simp only [θ, Env.setVar, if_neg (by decide : "copy.input.count" ≠ "answer.copy")]
      rw [rSelect.frame_var "copy.input.count" (by decide)]; exact hn
    · simpa [θ] using hSignReadyυ.2.2.2.2.2.2.1
  have hNθ : θ.vars "source.N" = N := by
    simp only [θ, Env.setVar, if_neg (by decide : "source.N" ≠ "answer.copy")]
    rw [rSelect.frame_var "source.N" (by decide)]; exact hNσ
  have hMθ : θ.vars "source.M" = M := by
    simp only [θ, Env.setVar, if_neg (by decide : "source.M" ≠ "answer.copy")]
    rw [rSelect.frame_var "source.M" (by decide)]; exact hMσ
  obtain ⟨τ, rPoint, hOutputτ, hReadReadyτ, hNτ, hMτ, hInputτ⟩ :=
    (emitSelectedPoint_spec C hN hM value copy hBudget) θ ⟨hReadReady, hNθ, hMθ⟩
  have rAll : Run B emitSignPoint σ τ
      (76 * paperCopyCount N M + (100 * M + 48) * N + 24) := by
    exact (rSelect.seq (rCopy.seq rPoint)).mono (by omega)
  have hReadyτ : AnswerReady C hN hM value τ := by
    refine ⟨?_, hNτ, hMτ, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hReadReadyτ with ⟨_, hq, hr, hw, hl, hn, ha⟩
      refine ⟨?_, hq, hr, hw, hl, hn, ha⟩
      rw [rAll.frame_var "copy.copy.count" (by decide)]
      exact hGoodReady.1
    · rw [rAll.frame_var "block.baseWires" (by decide)]; exact hBase
    · rw [rAll.frame_var "sorter.correctedGates" (by decide)]; exact hCorrectedσ
    · rw [rAll.frame_var "sorter.rawGateBase" (by decide)]; exact hRaw
    · rw [rAll.frame_arr "answer.goodCopies" (by decide)]; exact hGoodArray
    · rw [run_array_length rAll]; exact hHitLength
  refine ⟨τ, rAll, ?_, hReadyτ, ?_⟩
  · simpa [θ, hOutputυ, copy] using hOutputτ
  · simpa [θ, hInputυ] using hInputτ

end StrongSpernerAnswerSignPointRAM
end FairDivision.FE.Hardness
