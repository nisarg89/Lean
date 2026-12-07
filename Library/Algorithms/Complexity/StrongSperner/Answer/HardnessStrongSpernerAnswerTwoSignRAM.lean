import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerSignPointRAM
import Mathlib.Tactic

/-!
# The complete physical 2N-witness output loop

The first N requests ask for negative witnesses and the next N for
positive witnesses. Each request physically constructs the hit table,
selects the first good copy of that sign, and serializes its N unary-
decoded coordinates. The resulting word is exactly the computable
answer word in the manuscript certificate.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerTwoSignRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerSignPointRAM
open StrongSpernerAnswerGoodTableRAM
open StrongSpernerRootMapWordBounds


def witnessCoordinate {N : ℕ} : Fin (N + N) → Fin N := Fin.addCases id id

def witnessSign {N : ℕ} : Fin (N + N) → Bool :=
  Fin.addCases (fun _ => false) (fun _ => true)

private theorem addCases_addNat_same {N : ℕ} {α : Type}
    (left right : Fin N → α) (i : Fin N) :
    Fin.addCases left right (i.addNat N) = right i := by
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]


def prepareWitnessRequest : Com :=
  .seq
    (.ite (.lt (.var "answer.witness") (.var "source.N"))
      (.seq (.assign "sign.coordinate" (.var "answer.witness"))
        (.assign "sign.sign" (.lit 0)))
      (.seq (.assign "sign.coordinate" (.sub (.var "answer.witness") (.var "source.N")))
        (.assign "sign.sign" (.lit 1))))
    (.assign "sign.count" (.var "copy.copy.count"))

/-- The fixed request dispatcher implements the manuscript's two
consecutive sign blocks, with no variable-sized control text. -/
theorem prepareWitnessRequest_spec {N K B : ℕ} (w : Fin (N + N))
    (hB : 3 < B) (hNB : N < B) (hWB : N + N < B) (hKB : K < B) :
    Spec B
      (fun σ => σ.vars "answer.witness" = w.val ∧
        σ.vars "source.N" = N ∧ σ.vars "copy.copy.count" = K)
      prepareWitnessRequest
      (fun σ τ => τ.vars "sign.coordinate" = (witnessCoordinate w).val ∧
        τ.vars "sign.sign" = bitWord (witnessSign w) ∧
        τ.vars "sign.count" = K ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      16 := by
  intro σ ⟨hW, hN, hK⟩
  refine Fin.addCases (motive := fun w =>
    σ.vars "answer.witness" = w.val →
      ∃ τ, Run B prepareWitnessRequest σ τ 16 ∧
        τ.vars "sign.coordinate" = (witnessCoordinate w).val ∧
        τ.vars "sign.sign" = bitWord (witnessSign w) ∧
        τ.vars "sign.count" = K ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
    ?_ ?_ w hW
  · intro i hi
    have hiLt := i.isLt
    have hIndexB := hiLt.trans hNB
    dsimp [prepareWitnessRequest]
    run_vcg
    all_goals simp_all [witnessCoordinate, witnessSign, bitWord] <;> omega
  · intro i hi
    have hIndexB : N + i.val < B := (Nat.add_lt_add_left i.isLt N).trans hWB
    dsimp [prepareWitnessRequest]
    run_vcg
    all_goals simp_all [witnessCoordinate, witnessSign, bitWord, addCases_addNat_same] <;> omega

/-- The already produced sign witnesses, before the current request. -/
def answerPrefix {N M : ℕ} (points : Fin (N + N) → Fin N → Fin M) (i : ℕ) : List Bool :=
  ((List.ofFn points).take i).flatMap (strongSpernerPointBits M N)

@[simp] theorem answerPrefix_zero {N M : ℕ}
    (points : Fin (N + N) → Fin N → Fin M) : answerPrefix points 0 = [] := by
  simp [answerPrefix]

theorem answerPrefix_step {N M : ℕ}
    (points : Fin (N + N) → Fin N → Fin M) (w : Fin (N + N)) :
    answerPrefix points (w.val + 1) = answerPrefix points w.val ++
      strongSpernerPointBits M N (points w) := by
  unfold answerPrefix
  rw [List.take_succ_eq_append_getElem (by simp), List.flatMap_append]
  simp

private theorem pointTableBits_eq_flatMap {N M K : ℕ}
    (points : Fin K → Fin N → Fin M) :
    strongSpernerPointTableBits N M K points =
      (List.ofFn points).flatMap (strongSpernerPointBits M N) := by
  induction K with
  | zero => simp [strongSpernerPointTableBits]
  | succ K ih =>
      simp [strongSpernerPointTableBits, List.ofFn_succ, ih] <;> rfl

theorem answerPrefix_full {N M : ℕ}
    (points : Fin (N + N) → Fin N → Fin M) :
    answerPrefix points (N + N) = strongSpernerTwoSignAnswerBits points := by
  have hTake : (List.ofFn points).take (N + N) = List.ofFn points :=
    List.take_of_length_le (by simp)
  simp [answerPrefix, strongSpernerTwoSignAnswerBits, pointTableBits_eq_flatMap, hTake]


def emitWitnessPoint : Com := .seq prepareWitnessRequest emitSignPoint

def emitTwoSignStep : Com :=
  .seq emitWitnessPoint
    (.assign "answer.witness" (.add (.var "answer.witness") (.lit 1)))

def emitTwoSignAnswer : Com :=
  .seq (.assign "answer.witness" (.lit 0))
    (.while (.lt (.var "answer.witness") (.var "answer.witness.count")) emitTwoSignStep)

/-- Compute the hit table, leftmost copy, and complete point for one
position of the manuscript's exact 2N-word output. -/
theorem emitWitnessPoint_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (w : Fin (N + N))
    (hB : 13 < B) (hCopies : paperCopyCount N M < B) (hWitness : N + N < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    let points := (C.promisedLabel hM).goodCopyFirstSignPoints (paperCopyCount_pos N M hN hM)
      (unaryPoint hM (C.paperSelectionCopiesFin hN hM
        (C.restrictedPaperRawValueFin hN hM value)))
      (C.paperSelectionGoodFin hN hM (C.restrictedPaperRawValueFin hN hM value))
    Spec B (fun σ => AnswerReady C hN hM value σ ∧ σ.vars "answer.witness" = w.val)
      emitWitnessPoint
      (fun σ τ => τ.out = σ.out ++ bitWords (strongSpernerPointBits M N (points w)) ∧
        AnswerReady C hN hM value τ ∧ τ.inp = σ.inp)
      (76 * paperCopyCount N M + (100 * M + 48) * N + 40) := by
  dsimp
  intro σ ⟨hReady, hWitnessσ⟩
  obtain ⟨υ, rRequest, hCoord, hSign, hCount, hArrays, hInput, hOutput⟩ :=
    (prepareWitnessRequest_spec w (by omega) (by omega) hWitness hCopies) σ
      ⟨hWitnessσ, hReady.2.1, hReady.1.1⟩
  have hReadyυ : AnswerReady C hN hM value υ := by
    rcases hReady with ⟨hGood, hn, hm, hb, hc, hr, hg, hh⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hGood with ⟨hk, hq, hroot, hw, hl, hnm, ha⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rRequest.frame_var "copy.copy.count" (by decide)]; exact hk
      · rw [rRequest.frame_var "copy.q" (by decide)]; exact hq
      · rw [rRequest.frame_var "copy.rootBase" (by decide)]; exact hroot
      · rw [rRequest.frame_var "copy.pairWidth" (by decide)]; exact hw
      · rw [rRequest.frame_var "copy.lastPort" (by decide)]; exact hl
      · rw [rRequest.frame_var "copy.input.count" (by decide)]; exact hnm
      · simpa [hArrays] using ha
    · rw [rRequest.frame_var "source.N" (by decide)]; exact hn
    · rw [rRequest.frame_var "source.M" (by decide)]; exact hm
    · rw [rRequest.frame_var "block.baseWires" (by decide)]; exact hb
    · rw [rRequest.frame_var "sorter.correctedGates" (by decide)]; exact hc
    · rw [rRequest.frame_var "sorter.rawGateBase" (by decide)]; exact hr
    · simpa [hArrays] using hg
    · simpa [hArrays] using hh
  obtain ⟨τ, rPoint, hOutputτ, hReadyτ, hInputτ⟩ :=
    (emitSignPoint_spec C hN hM value hValue (witnessCoordinate w) (witnessSign w)
      hB hCopies hCorrected hWires hBudget) υ ⟨hReadyυ, hCoord, hSign, hCount⟩
  have hPoint : (C.promisedLabel hM).goodCopyFirstSignPoints
      (paperCopyCount_pos N M hN hM)
      (unaryPoint hM (C.paperSelectionCopiesFin hN hM
        (C.restrictedPaperRawValueFin hN hM value)))
      (C.paperSelectionGoodFin hN hM (C.restrictedPaperRawValueFin hN hM value)) w =
      unaryPoint hM (C.paperSelectionCopiesFin hN hM (C.restrictedPaperRawValueFin hN hM value))
        (selectedCopy C hN hM value (witnessCoordinate w) (witnessSign w)) := by
    refine Fin.addCases ?_ ?_ w
    · intro i; simp [StrongSpernerLabel.goodCopyFirstSignPoints, witnessCoordinate,
        witnessSign, selectedCopy]
    · intro i; simp [StrongSpernerLabel.goodCopyFirstSignPoints, witnessCoordinate,
        witnessSign, selectedCopy, addCases_addNat_same]
  refine ⟨τ, ?_, ?_, hReadyτ, hInputτ.trans hInput⟩
  · exact (rRequest.seq rPoint).mono (by omega)
  · rw [hPoint]
    simpa [hOutput] using hOutputτ

/-- All 2N requested witnesses are physically computed and emitted in
exact manuscript order. -/
theorem emitTwoSignAnswer_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (hB : 13 < B) (hCopies : paperCopyCount N M < B) (hWitness : N + N < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => AnswerReady C hN hM value σ ∧ σ.vars "answer.witness.count" = N + N)
      emitTwoSignAnswer
      (fun σ τ => τ.out = σ.out ++ bitWords (C.restrictedPaperFirstSignWordFin hN hM value) ∧
        AnswerReady C hN hM value τ ∧ τ.inp = σ.inp)
      ((76 * paperCopyCount N M + (100 * M + 48) * N + 48) * (N + N) + 6) := by
  intro σ ⟨hReady, hCount⟩
  let points := (C.promisedLabel hM).goodCopyFirstSignPoints (paperCopyCount_pos N M hN hM)
    (unaryPoint hM (C.paperSelectionCopiesFin hN hM
      (C.restrictedPaperRawValueFin hN hM value)))
    (C.paperSelectionGoodFin hN hM (C.restrictedPaperRawValueFin hN hM value))
  let I := fun ρ : Env => AnswerReady C hN hM value ρ ∧
    ρ.vars "answer.witness.count" = N + N ∧ ρ.vars "answer.witness" ≤ N + N ∧
    ρ.inp = σ.inp ∧ ρ.out = σ.out ++ bitWords (answerPrefix points (ρ.vars "answer.witness"))
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.witness" < N + N)
      emitTwoSignStep
      (fun ρ τ => I τ ∧ τ.vars "answer.witness" = ρ.vars "answer.witness" + 1)
      (76 * paperCopyCount N M + (100 * M + 48) * N + 44) := by
    intro ρ ⟨⟨hReadyρ, hCountρ, hLe, hInput, hOutput⟩, hLt⟩
    let w : Fin (N + N) := ⟨ρ.vars "answer.witness", hLt⟩
    obtain ⟨υ, rPoint, hOutputυ, hReadyυ, hInputυ⟩ :=
      (emitWitnessPoint_spec C hN hM value hValue w hB hCopies hWitness
        hCorrected hWires hBudget) ρ ⟨hReadyρ, rfl⟩
    have hWitnessυ : υ.vars "answer.witness" = w.val := by
      rw [rPoint.frame_var "answer.witness" (by decide)]
    have hNextB : w.val + 1 < B := (Nat.succ_le_of_lt w.isLt).trans_lt hWitness
    have hWitnessBound : υ.vars "answer.witness" < B := by
      rw [hWitnessυ]
      exact w.isLt.trans hWitness
    have eNext : (Expr.add (.var "answer.witness") (.lit 1)).evalB B υ =
        some (w.val + 1) := by
      apply evalB_bin
      · exact evalB_var_iff.mpr ⟨hWitnessυ.symm, hWitnessBound⟩
      · exact evalB_lit (by omega)
      · exact hNextB
    let τ := υ.setVar "answer.witness" (w.val + 1)
    have rInc : Run B (.assign "answer.witness"
        (.add (.var "answer.witness") (.lit 1))) υ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eNext
    have rAll : Run B emitTwoSignStep ρ τ
        (76 * paperCopyCount N M + (100 * M + 48) * N + 44) := by
      simpa [emitTwoSignStep] using rPoint.seq rInc
    refine ⟨τ, rAll, ?_, by simp [τ, w]⟩
    refine ⟨by simpa [AnswerReady, GoodTableReady, τ] using hReadyυ, ?_,
      by simp [τ], by simpa [τ, hInputυ] using hInput, ?_⟩
    · rw [rAll.frame_var "answer.witness.count" (by decide)]; exact hCountρ
    · change υ.out = σ.out ++ bitWords (answerPrefix points (w.val + 1))
      rw [answerPrefix_step points w, hOutputυ, hOutput]
      simp [points, w, bitWords, List.map_append, List.append_assoc]
  have hLoop := Spec.forRangeZero "answer.witness" "answer.witness.count" I (N + N)
    (76 * paperCopyCount N M + (100 * M + 48) * N + 44) hWitness
    (fun ρ hρ => hρ.2.2.1) (fun ρ hρ => hρ.2.1) hStep
  have hInitial : I (σ.setVar "answer.witness" 0) := by
    refine ⟨by simpa [AnswerReady, GoodTableReady] using hReady,
      by simpa using hCount, by simp, by simp, by simp [bitWords]⟩
  obtain ⟨τ, hr, hFinal, hCursor⟩ := hLoop σ hInitial
  refine ⟨τ, by simpa [emitTwoSignAnswer, Nat.add_assoc] using hr, ?_, hFinal.1,
    hFinal.2.2.2.1⟩
  simpa [hCursor, answerPrefix_full, points,
    StrongSpernerCircuit.restrictedPaperFirstSignWordFin] using hFinal.2.2.2.2

end StrongSpernerAnswerTwoSignRAM
end FairDivision.FE.Hardness
