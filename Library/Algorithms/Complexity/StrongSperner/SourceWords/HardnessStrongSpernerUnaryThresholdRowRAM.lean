import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdCellPairRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical threshold row

At a fixed prefix length `k`, the inner loop writes both slots for
thresholds `r=0,...,M`. It leaves the public gate cursor at the start
of the next row.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdCellPairRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerUnaryGateNumeric
open StrongSpernerLabelBoolGateStoreRAM

private def rowBase (M k : ℕ) : ℕ :=
  M + 2 * (M + 1) * k

/-- One cell pair followed by the threshold-cursor increment. -/
def thresholdRowBody : Com :=
  .seq emitUnaryThresholdCellPair
    (.assign "unary.threshold"
      (.add (.var "unary.threshold") (.lit 1)))

def emitUnaryThresholdRow : Com :=
  .seq (.assign "unary.threshold" (.lit 0))
    (.while (.lt (.var "unary.threshold") (.var "unary.threshold.count")) thresholdRowBody)

private def RowInvariant
    (M k : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryThresholdCircuit M
  ρ.vars "unary.threshold" ≤ M + 1 ∧
    ρ.vars "unary.threshold.count" = M + 1 ∧
    ρ.vars "raw.gate.i" =
      rowBase M k +
        2 * ρ.vars "unary.threshold" ∧
    LabelBoolGatePrefixes Q
      (rowBase M k +
        2 * ρ.vars "unary.threshold") ρ ∧
    ρ.vars "unary.row" = k ∧
    ρ.vars "unary.prevRowBase" =
      thresholdPreviousRowBase M k ∧
    ρ.vars "unary.rowBase" =
      thresholdCurrentRowBase M k ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryThresholdRow_spec
    (M B : ℕ) (k : Fin (M + 1))
    (hB : 7 < B)
    (hM : M < B)
    (hcount : M + 1 < B)
    (hgateB : unaryDecoderThresholdGates M < B)
    (hprev : thresholdPreviousRowBase M k.val < B)
    (hcurrent : thresholdCurrentRowBase M k.val < B)
    (hcellBounds : ∀ r : Fin (M + 1),
      2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val - 1 < B ∧
      thresholdPreviousRowBase M k.val +
        2 * r.val + 1 < B ∧
      thresholdCurrentRowBase M k.val +
        2 * r.val < B) :
    let Q := unaryThresholdCircuit M
    Spec B
      (fun σ =>
        σ.vars "unary.threshold.count" = M + 1 ∧
        σ.vars "raw.gate.i" =
          rowBase M k.val ∧
        σ.vars "unary.row" = k.val ∧
        σ.vars "unary.prevRowBase" =
          thresholdPreviousRowBase M k.val ∧
        σ.vars "unary.rowBase" =
          thresholdCurrentRowBase M k.val ∧
        LabelBoolGatePrefixes Q
          (rowBase M k.val) σ)
      emitUnaryThresholdRow
      (fun σ τ =>
        LabelBoolGatePrefixes Q
          (rowBase M (k.val + 1)) τ ∧
        τ.vars "raw.gate.i" =
          rowBase M (k.val + 1) ∧
        τ.vars "unary.threshold" = M + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((2 + (4 + 40 + 30 + 9) + 4 + 2 +
          (4 + 40 + 30 + 9) + 4 + 4 + 4) *
        (M + 1) + 6) := by
  dsimp
  intro σ ⟨hcountσ, htargetσ,
    hrowσ, hprevσ, hcurrentσ,
    hprefixσ⟩
  let Q := unaryThresholdCircuit M
  let I := RowInvariant M k.val σ.inp σ.out
  let P := 2 + (4 + 40 + 30 + 9) + 4 + 2 +
    (4 + 40 + 30 + 9) + 4 + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.threshold" < M + 1)
      thresholdRowBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.threshold" =
          ρ.vars "unary.threshold" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hcountρ,
      htargetρ, hprefixρ,
      hrowρ, hprevρ, hcurrentρ,
      hinρ, houtρ⟩, hlt⟩
    let r : Fin (M + 1) :=
      ⟨ρ.vars "unary.threshold", hlt⟩
    have hj :
        (unaryThresholdCellGate k r 0).val =
          rowBase M k.val + 2 * r.val := by
      rw [unaryThresholdCellGate_numeric]
      simp [rowBase]
      ring
    obtain ⟨htwice, hprevSum,
      handFirst, horFirst, horSecond⟩ :=
      hcellBounds r
    obtain ⟨υ, hrCell, hprefixυ,
      htargetυ, hthresholdυ,
      hinυ, houtυ⟩ :=
      (emitUnaryThresholdCellPair_spec k r
        hB hM hgateB hprev hcurrent
        htwice hprevSum handFirst
        horFirst horSecond)
        ρ ⟨by simpa [hj] using htargetρ,
          hrowρ, rfl, hprevρ,
          hcurrentρ,
          by simpa [hj] using hprefixρ⟩
    have hnextB : r.val + 1 < B := by
      omega
    have eThreshold :
        (Expr.var "unary.threshold").evalB B υ =
          some r.val := by
      simpa [hthresholdυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.threshold")
          (by simpa [hthresholdυ] using
            hlt.trans hcount))
    have eNext :
        (Expr.add (.var "unary.threshold")
          (.lit 1)).evalB B υ =
            some (r.val + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eThreshold
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hthresholdυ,
            Bop.apply_add] using hnextB))
    let θ := υ.setVar "unary.threshold"
      (r.val + 1)
    have hrInc : Run B
        (.assign "unary.threshold"
          (.add (.var "unary.threshold") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have hrBoth := hrCell.seq hrInc
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [hrBoth.frame_var "unary.threshold.count"
          (by decide)]
        exact hcountρ
      · simpa [θ, hj, rowBase, Nat.mul_add, Nat.add_assoc]
          using htargetυ
      · simpa [θ, hj, rowBase, Nat.mul_add, Nat.add_assoc,
          LabelBoolGatePrefixes]
          using hprefixυ
      · rw [hrBoth.frame_var "unary.row"
          (by decide)]
        exact hrowρ
      · rw [hrBoth.frame_var "unary.prevRowBase"
          (by decide)]
        exact hprevρ
      · rw [hrBoth.frame_var "unary.rowBase"
          (by decide)]
        exact hcurrentρ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [thresholdRowBody, P]
        using hrBoth,
      hIθ, by simp [θ, r]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.threshold" ≤ M + 1 :=
    fun _ h => h.1
  have hcount' : ∀ ρ, I ρ →
      ρ.vars "unary.threshold.count" = M + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.threshold" "unary.threshold.count"
      I (M + 1) P hcount hle hcount' hstep
  have hpre : I
      (σ.setVar "unary.threshold" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar] using htargetσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hprefixσ
    · simpa [Env.setVar] using hrowσ
    · simpa [Env.setVar] using hprevσ
    · simpa [Env.setVar] using hcurrentσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, htargetτ, hprefixτ,
      _, _, _, hinτ, houtτ⟩
  have hrowNext :
      rowBase M k.val + 2 * (M + 1) =
        rowBase M (k.val + 1) := by
    simp [rowBase]
    ring
  exact ⟨τ,
    by simpa [emitUnaryThresholdRow, P]
      using hr,
    by simpa [hcursorτ, hrowNext]
      using hprefixτ,
    by simpa [hcursorτ, hrowNext]
      using htargetτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerUnaryThresholdRowRAM
end FairDivision.FE.Hardness
