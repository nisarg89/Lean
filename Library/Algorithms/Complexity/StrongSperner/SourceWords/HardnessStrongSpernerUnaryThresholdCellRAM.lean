import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdTwiceRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateStoreRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdNumericFields
import Mathlib.Tactic

/-!
# One physical threshold-table gate record

The fixed command computes `2r`, chooses the five-case kind, chooses
constant/AND/OR operands, and stores the three columns in the
immutable local-decoder bank. The postcondition is the exact finite
`unaryThresholdCircuit` gate, not an abstract arithmetic table.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdTwiceRAM
open StrongSpernerUnaryThresholdKindRAM
open StrongSpernerUnaryThresholdOperandsRAM
open StrongSpernerUnaryThresholdNumericFields
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerRawGateArraysRAM
open MarketTagArrayPrefix

def emitUnaryThresholdCell : Com :=
  .seq prepareTwiceThreshold
    (.seq chooseThresholdCellKind
      (.seq chooseThresholdCellOperands
        storeLabelGateTriple))

theorem emitUnaryThresholdCell_spec
    {M B : ℕ}
    (k r : Fin (M + 1)) (slot : Fin 2)
    (hB : 7 < B)
    (hM : M < B)
    (hgateB : unaryDecoderThresholdGates M < B)
    (hprev : thresholdPreviousRowBase M k.val < B)
    (hcurrent : thresholdCurrentRowBase M k.val < B)
    (htwice : 2 * r.val < B)
    (hprevSum :
      thresholdPreviousRowBase M k.val +
        2 * r.val < B)
    (handFirst :
      thresholdPreviousRowBase M k.val +
        2 * r.val - 1 < B)
    (horFirst :
      thresholdPreviousRowBase M k.val +
        2 * r.val + 1 < B)
    (horSecond :
      thresholdCurrentRowBase M k.val +
        2 * r.val < B) :
    let Q := unaryThresholdCircuit M
    let j := unaryThresholdCellGate k r slot
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.row" = k.val ∧
        σ.vars "unary.threshold" = r.val ∧
        σ.vars "unary.slot" = slot.val ∧
        σ.vars "unary.prevRowBase" =
          thresholdPreviousRowBase M k.val ∧
        σ.vars "unary.rowBase" =
          thresholdCurrentRowBase M k.val ∧
        LabelBoolGatePrefixes Q j.val σ)
      emitUnaryThresholdCell
      (fun σ τ =>
        LabelBoolGatePrefixes Q (j.val + 1) τ ∧
        τ.vars "raw.gate.i" = j.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (4 + 40 + 30 + 9) := by
  dsimp
  intro σ ⟨hcursorσ, hrowσ,
    hthresholdσ, hslotσ,
    hprevσ, hcurrentσ,
    hprefixσ⟩
  let Q := unaryThresholdCircuit M
  let j := unaryThresholdCellGate k r slot
  have hrB : r.val < B := by omega
  have hkB : k.val < B := by omega
  obtain ⟨υ, hrTwice, htwiceυ,
    hthresholdυ, harrυ, hinυ, houtυ⟩ :=
    (prepareTwiceThreshold_spec B r.val
      (by omega) hrB htwice)
      σ hthresholdσ
  have hrowυ : υ.vars "unary.row" = k.val := by
    rw [hrTwice.frame_var "unary.row"
      (by decide)]
    exact hrowσ
  have hslotυ : υ.vars "unary.slot" =
      slot.val := by
    rw [hrTwice.frame_var "unary.slot"
      (by decide)]
    exact hslotσ
  have hprevυ : υ.vars "unary.prevRowBase" =
      thresholdPreviousRowBase M k.val := by
    rw [hrTwice.frame_var "unary.prevRowBase"
      (by decide)]
    exact hprevσ
  have hcurrentυ : υ.vars "unary.rowBase" =
      thresholdCurrentRowBase M k.val := by
    rw [hrTwice.frame_var "unary.rowBase"
      (by decide)]
    exact hcurrentσ
  obtain ⟨θ, hrKind, hkindθ,
    harrθ, hinθ, houtθ⟩ :=
    (chooseThresholdCellKind_spec
      B M k.val r.val slot.val
      (by omega) hkB hrB
      (by omega))
      υ ⟨hrowυ, hthresholdυ, hslotυ⟩
  have hslotθ : θ.vars "unary.slot" =
      slot.val := by
    rw [hrKind.frame_var "unary.slot"
      (by decide)]
    exact hslotυ
  have hrowθ : θ.vars "unary.row" =
      k.val := by
    rw [hrKind.frame_var "unary.row"
      (by decide)]
    exact hrowυ
  have hprevθ : θ.vars "unary.prevRowBase" =
      thresholdPreviousRowBase M k.val := by
    rw [hrKind.frame_var "unary.prevRowBase"
      (by decide)]
    exact hprevυ
  have hcurrentθ : θ.vars "unary.rowBase" =
      thresholdCurrentRowBase M k.val := by
    rw [hrKind.frame_var "unary.rowBase"
      (by decide)]
    exact hcurrentυ
  have htwiceθ : θ.vars "unary.twiceThreshold" =
      2 * r.val := by
    rw [hrKind.frame_var "unary.twiceThreshold"
      (by decide)]
    exact htwiceυ
  obtain ⟨κ, hrOperands, ha0κ,
    ha1κ, harrκ, hinκ, houtκ⟩ :=
    (chooseThresholdCellOperands_spec
      B M k.val r.val slot.val
      (by omega) hkB hrB
      (by omega)
      hprev hcurrent htwice
      hprevSum handFirst
      horFirst horSecond)
      θ ⟨hkindθ, hslotθ,
        hrowθ, hprevθ,
        hcurrentθ, htwiceθ⟩
  have hrAll := hrTwice.seq
    (hrKind.seq hrOperands)
  have hcursorκ : κ.vars "raw.gate.i" =
      j.val := by
    rw [hrAll.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorσ
  have hprefixκ : LabelBoolGatePrefixes Q
      j.val κ := by
    rcases hprefixσ with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hrAll.frame_arr "label.kind"
        (by decide)]
      exact h0
    · rw [hrAll.frame_arr "label.arg0"
        (by decide)]
      exact h1
    · rw [hrAll.frame_arr "label.arg1"
        (by decide)]
      exact h2
  have hkindκ : κ.vars "source.kind" =
      (thresholdCellTriple M k.val
        r.val slot.val).1 := by
    rw [hrOperands.frame_var "source.kind"
      (by decide)]
    exact hkindθ
  have htriple := unaryThresholdCell_triple
    k r slot
  have hregisters : GenericBoolGateRegisters
      Q j κ := by
    refine ⟨hcursorκ, ?_, ?_, ?_⟩
    · simpa [Q, j] using
        hkindκ.trans (congrArg
          (fun x => x.1) htriple).symm
    · simpa [Q, j] using
        ha0κ.trans (congrArg
          (fun x => x.2.1) htriple).symm
    · simpa [Q, j] using
        ha1κ.trans (congrArg
          (fun x => x.2.2) htriple).symm
  obtain ⟨τ, hrStore, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (storeLabelBoolGateTriple_spec Q j
      hB hM hgateB)
      κ ⟨hregisters, hprefixκ⟩
  have hcursorτ : τ.vars "raw.gate.i" =
      j.val := by
    rw [hrStore.frame_var "raw.gate.i"
      (by decide)]
    exact hcursorκ
  exact ⟨τ,
    by simpa [emitUnaryThresholdCell]
      using hrTwice.seq (hrKind.seq (hrOperands.seq hrStore)),
    hprefixτ, hcursorτ,
    by rw [hinτ, hinκ, hinθ, hinυ],
    by rw [houtτ, houtκ, houtθ, houtυ]⟩

end StrongSpernerUnaryThresholdCellRAM
end FairDivision.FE.Hardness
