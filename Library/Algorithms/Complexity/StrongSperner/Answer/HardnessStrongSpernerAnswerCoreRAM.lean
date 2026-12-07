import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerAssignmentReaderRAM
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerTwoSignRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Physical answer parser, good-copy producer, and complete witness writer

The only incoming data are the public three-valued assignment bits and
numeric source dimensions. The assignment bank is filled by the reader;
the good-copy bank is filled by actual leaf scans; the full 2N answer
word is then emitted by the exact first-sign/point command.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerCoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open StrongSpernerAnswerAssignmentReaderRAM
open StrongSpernerAnswerGoodTableRAM
open StrongSpernerAnswerSignPointRAM
open StrongSpernerAnswerTwoSignRAM
open StrongSpernerSorterInputWireNumeric
open StrongSpernerRootMapWordBounds
open FairDivision.FE.RAMArrayLengthPreservation

/-- Numeric values required by the fixed answer program. There is no
semantic data or table-producer field in this scalar predicate. -/
def AnswerScalars {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (σ : Env) : Prop :=
  σ.vars "source.N" = N ∧ σ.vars "source.M" = M ∧
  σ.vars "copy.copy.count" = paperCopyCount N M ∧
  σ.vars "copy.q" = paperPurifyGates N M ∧
  σ.vars "copy.rootBase" = 12 + 2 * (N * M) ∧
  σ.vars "copy.pairWidth" = 2 * paperPurifyGates N M ∧
  σ.vars "copy.lastPort" = 2 * (paperPurifyGates N M - 1) + 1 ∧
  σ.vars "copy.input.count" = N * M ∧
  σ.vars "block.baseWires" = labelBoolWireBase N M (paperPurifyGates N M) ∧
  σ.vars "sorter.correctedGates" = C.correctedUnaryGates ∧
  σ.vars "sorter.rawGateBase" = N * unaryDecoderGates M + gates ∧
  σ.vars "answer.witness.count" = N + N ∧
  σ.vars "answer.wires" = (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount

/-- Data bank lengths only. All three banks may initially contain zeros. -/
def AnswerBankLengths {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (σ : Env) : Prop :=
  (σ.arrs "answer.assignment").length = (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount ∧
  (σ.arrs "answer.goodCopies").length = paperCopyCount N M ∧
  (σ.arrs "sign.hits").length = paperCopyCount N M


def produceAnswer : Com :=
  .seq readAssignment (.seq produceGoodCopyTable emitTwoSignAnswer)


def answerCoreCost (N M wires : ℕ) : ℕ :=
  (20 * wires + 6) + ((44 * (N * M) + 19) * paperCopyCount N M + 6) +
    ((76 * paperCopyCount N M + (100 * M + 48) * N + 48) * (N + N) + 6)

/-- Complete physical answer extraction, with all data banks produced
from the input bits by the displayed command. -/
theorem produceAnswer_spec
    {N M gates B : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value)
    (tail : List ℕ)
    (hB : 13 < B) (hCopies : paperCopyCount N M < B) (hWitness : N + N < B)
    (hCorrected : C.correctedUnaryGates < B)
    (hRawWires : C.labelStageWires (paperPurifyGates N M) +
      (N * paperSorterSteps (paperPurifyGates N M + 1)) * 5 < B)
    (hWires : (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount < B)
    (hBudget : rootMapWordBudget N M (paperPurifyGates N M) < B) :
    Spec B
      (fun σ => AnswerScalars C hN hM σ ∧ AnswerBankLengths C hN hM σ ∧
        σ.inp = bitWords (pureAssignmentBits _ value) ++ tail)
      produceAnswer
      (fun σ τ => τ.out = σ.out ++ bitWords (C.restrictedPaperFirstSignWordFin hN hM value) ∧
        τ.inp = tail)
      (answerCoreCost N M (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount) := by
  intro σ ⟨hScalar, hLengths, hInput⟩
  rcases hScalar with ⟨hn, hm, hk, hq, hr, hw, hl, hnm, hb, hc, hraw, hWitnessCount, hWireCount⟩
  obtain ⟨υ, rRead, hAssignment, hInputυ, hOutputυ⟩ :=
    (readAssignment_spec value tail (by omega) hWires) σ
      ⟨hWireCount, hLengths.1, hInput⟩
  have hGoodReadyυ : GoodTableReady C hN hM value υ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hAssignment⟩
    · rw [rRead.frame_var "copy.copy.count" (by decide)]; exact hk
    · rw [rRead.frame_var "copy.q" (by decide)]; exact hq
    · rw [rRead.frame_var "copy.rootBase" (by decide)]; exact hr
    · rw [rRead.frame_var "copy.pairWidth" (by decide)]; exact hw
    · rw [rRead.frame_var "copy.lastPort" (by decide)]; exact hl
    · rw [rRead.frame_var "copy.input.count" (by decide)]; exact hnm
  have hGoodLengthυ : (υ.arrs "answer.goodCopies").length = paperCopyCount N M := by
    rw [run_array_length rRead]; exact hLengths.2.1
  obtain ⟨θ, rGood, hGood, hGoodReadyθ, hInputθ, hOutputθ⟩ :=
    (produceGoodCopyTable_spec C hN hM value hBudget) υ ⟨hGoodReadyυ, hGoodLengthυ⟩
  have rFirst := rRead.seq rGood
  have hReadyθ : AnswerReady C hN hM value θ := by
    refine ⟨hGoodReadyθ, ?_, ?_, ?_, ?_, ?_, hGood, ?_⟩
    · rw [rFirst.frame_var "source.N" (by decide)]; exact hn
    · rw [rFirst.frame_var "source.M" (by decide)]; exact hm
    · rw [rFirst.frame_var "block.baseWires" (by decide)]; exact hb
    · rw [rFirst.frame_var "sorter.correctedGates" (by decide)]; exact hc
    · rw [rFirst.frame_var "sorter.rawGateBase" (by decide)]; exact hraw
    · rw [run_array_length rFirst]; exact hLengths.2.2
  have hWitnessCountθ : θ.vars "answer.witness.count" = N + N := by
    rw [rFirst.frame_var "answer.witness.count" (by decide)]
    exact hWitnessCount
  obtain ⟨τ, rWrite, hOutputτ, _, hInputτ⟩ :=
    (emitTwoSignAnswer_spec C hN hM value hValue hB hCopies hWitness
      hCorrected hRawWires hBudget) θ ⟨hReadyθ, hWitnessCountθ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [produceAnswer, answerCoreCost, Nat.add_assoc] using rRead.seq (rGood.seq rWrite)
  · simpa [hOutputθ, hOutputυ] using hOutputτ
  · exact hInputτ.trans (hInputθ.trans hInputυ)

/-- The concrete physical output is accepted by the exact
StrongSperner relation for every valid source assignment. -/
theorem producedAnswer_sound
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (value : Fin (strongSpernerPaperCircuitFin C hN hM).fanoutClosedWireCount → PureValue)
    (hValue : (strongSpernerRestrictedPaperCircuitFin C hN hM).IsSolution value) :
    (C.promisedLabel hM).IsTwoSignAnswerWord
      (C.restrictedPaperFirstSignWordFin hN hM value) :=
  C.restrictedPaperFirstSignWordFin_sound hN hM value hValue

end StrongSpernerAnswerCoreRAM
end FairDivision.FE.Hardness
