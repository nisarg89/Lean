import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdRowBaseRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdCellRAM
import Mathlib.Tactic

/-!
# Both physical records of one unary threshold cell

The first record is the AND slot, the second is its OR slot. The fixed
command advances the public gate cursor between them and leaves it at
the next cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdCellPairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdCellRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerUnaryGateNumeric
open StrongSpernerLabelBoolGateStoreRAM

/-- Two slots of one threshold cell, with fixed literal slot tags. -/
def emitUnaryThresholdCellPair : Com :=
  .seq (.assign "unary.slot" (.lit 0))
    (.seq emitUnaryThresholdCell
      (.seq
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
        (.seq (.assign "unary.slot" (.lit 1))
          (.seq emitUnaryThresholdCell
            (.assign "raw.gate.i"
              (.add (.var "raw.gate.i") (.lit 1)))))))

theorem emitUnaryThresholdCellPair_spec
    {M B : ℕ}
    (k r : Fin (M + 1))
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
    let j := unaryThresholdCellGate k r 0
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.row" = k.val ∧
        σ.vars "unary.threshold" = r.val ∧
        σ.vars "unary.prevRowBase" =
          thresholdPreviousRowBase M k.val ∧
        σ.vars "unary.rowBase" =
          thresholdCurrentRowBase M k.val ∧
        LabelBoolGatePrefixes Q j.val σ)
      emitUnaryThresholdCellPair
      (fun σ τ =>
        LabelBoolGatePrefixes Q (j.val + 2) τ ∧
        τ.vars "raw.gate.i" = j.val + 2 ∧
        τ.vars "unary.threshold" = r.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + (4 + 40 + 30 + 9) + 4 + 2 +
        (4 + 40 + 30 + 9) + 4) := by
  dsimp
  intro σ ⟨hcursorσ, hrowσ,
    hthresholdσ, hprevσ,
    hcurrentσ, hprefixσ⟩
  let Q := unaryThresholdCircuit M
  let j0 := unaryThresholdCellGate k r 0
  let j1 := unaryThresholdCellGate k r 1
  change σ.vars "raw.gate.i" = j0.val at hcursorσ
  change LabelBoolGatePrefixes Q j0.val σ at hprefixσ
  have hj1 : j1.val = j0.val + 1 := by
    rw [unaryThresholdCellGate_numeric,
      unaryThresholdCellGate_numeric]
    omega
  have hjNextB : j0.val + 2 < B := by
    have hj : j1.val + 1 < B :=
      lt_of_le_of_lt (Nat.succ_le_of_lt j1.isLt) hgateB
    omega
  let σ0 := σ.setVar "unary.slot" 0
  have hrSlot0 : Run B
      (.assign "unary.slot" (.lit 0))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using
      Run.assign
        (evalB_lit (by omega : 0 < B))
  have hpre0 :
      σ0.vars "raw.gate.i" = j0.val ∧
      σ0.vars "unary.row" = k.val ∧
      σ0.vars "unary.threshold" = r.val ∧
      σ0.vars "unary.slot" = (0 : Fin 2).val ∧
      σ0.vars "unary.prevRowBase" =
        thresholdPreviousRowBase M k.val ∧
      σ0.vars "unary.rowBase" =
        thresholdCurrentRowBase M k.val ∧
      LabelBoolGatePrefixes Q j0.val σ0 := by
    refine ⟨by simp [σ0, hcursorσ],
      by simp [σ0, hrowσ],
      by simp [σ0, hthresholdσ],
      by simp [σ0],
      by simp [σ0, hprevσ],
      by simp [σ0, hcurrentσ],
      by simpa [σ0, LabelBoolGatePrefixes]
        using hprefixσ⟩
  obtain ⟨υ, hrFirst, hprefixυ,
    hcursorυ, hinυ, houtυ⟩ :=
    (emitUnaryThresholdCell_spec k r
      (0 : Fin 2) hB hM hgateB
      hprev hcurrent htwice
      hprevSum handFirst horFirst
      horSecond)
      σ0 hpre0
  change υ.vars "raw.gate.i" = j0.val at hcursorυ
  change LabelBoolGatePrefixes Q (j0.val + 1) υ at hprefixυ
  have enext0 :
      (Expr.add (.var "raw.gate.i")
        (.lit 1)).evalB B υ =
          some (j0.val + 1) := by
    have eidx : (Expr.var "raw.gate.i").evalB B υ =
        some j0.val := by
      simpa [hcursorυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa [hcursorυ] using
            j0.isLt.trans hgateB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eidx
        (evalB_lit (by omega : 1 < B))
        (by simpa only [hcursorυ,
          Bop.apply_add] using
          (by omega : j0.val + 1 < B)))
  let θ := υ.setVar "raw.gate.i"
    (j0.val + 1)
  have hrInc0 : Run B
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      υ θ 4 := by
    simpa [θ, Expr.size] using
      Run.assign enext0
  let κ := θ.setVar "unary.slot" 1
  have hrSlot1 : Run B
      (.assign "unary.slot" (.lit 1))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      Run.assign
        (evalB_lit (by omega : 1 < B))
  have hrBefore1 := hrSlot0.seq
    (hrFirst.seq (hrInc0.seq hrSlot1))
  have hpre1 :
      κ.vars "raw.gate.i" = j1.val ∧
      κ.vars "unary.row" = k.val ∧
      κ.vars "unary.threshold" = r.val ∧
      κ.vars "unary.slot" = (1 : Fin 2).val ∧
      κ.vars "unary.prevRowBase" =
        thresholdPreviousRowBase M k.val ∧
      κ.vars "unary.rowBase" =
        thresholdCurrentRowBase M k.val ∧
      LabelBoolGatePrefixes Q j1.val κ := by
    refine ⟨by simp [κ, θ, hj1],
      ?_, ?_, by simp [κ],
      ?_, ?_, ?_⟩
    · rw [hrBefore1.frame_var "unary.row"
        (by decide)]
      exact hrowσ
    · rw [hrBefore1.frame_var "unary.threshold"
        (by decide)]
      exact hthresholdσ
    · rw [hrBefore1.frame_var "unary.prevRowBase"
        (by decide)]
      exact hprevσ
    · rw [hrBefore1.frame_var "unary.rowBase"
        (by decide)]
      exact hcurrentσ
    · simpa [κ, θ, hj1,
        LabelBoolGatePrefixes]
        using hprefixυ
  obtain ⟨ζ, hrSecond, hprefixζ,
    hcursorζ, hinζ, houtζ⟩ :=
    (emitUnaryThresholdCell_spec k r
      (1 : Fin 2) hB hM hgateB
      hprev hcurrent htwice
      hprevSum handFirst horFirst
      horSecond)
      κ hpre1
  change ζ.vars "raw.gate.i" = j1.val at hcursorζ
  change LabelBoolGatePrefixes Q (j1.val + 1) ζ at hprefixζ
  have enext1 :
      (Expr.add (.var "raw.gate.i")
        (.lit 1)).evalB B ζ =
          some (j1.val + 1) := by
    have eidx : (Expr.var "raw.gate.i").evalB B ζ =
        some j1.val := by
      simpa [hcursorζ] using
        (evalB_var (B := B) (σ := ζ)
          (x := "raw.gate.i")
          (by simpa [hcursorζ] using
            j1.isLt.trans hgateB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eidx
        (evalB_lit (by omega : 1 < B))
        (by simpa only [hcursorζ,
          Bop.apply_add] using
          (by omega : j1.val + 1 < B)))
  let τ := ζ.setVar "raw.gate.i"
    (j1.val + 1)
  have hrInc1 : Run B
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      ζ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign enext1
  have hthresholdτ : τ.vars "unary.threshold" =
      r.val := by
    rw [hrInc1.frame_var "unary.threshold"
      (by decide),
      hrSecond.frame_var "unary.threshold"
        (by decide)]
    exact hpre1.2.2.1
  exact ⟨τ,
    by simpa [emitUnaryThresholdCellPair]
      using hrSlot0.seq
        (hrFirst.seq (hrInc0.seq
          (hrSlot1.seq (hrSecond.seq hrInc1)))),
    by simpa [τ, hj1, j0, Nat.add_assoc,
        LabelBoolGatePrefixes] using hprefixζ,
    by simp [τ, hj1, j0, Nat.add_assoc],
    hthresholdτ,
    by simpa [τ, κ, θ, σ0] using hinζ.trans hinυ,
    by simpa [τ, κ, θ, σ0] using houtζ.trans houtυ⟩

end StrongSpernerUnaryThresholdCellPairRAM
end FairDivision.FE.Hardness
