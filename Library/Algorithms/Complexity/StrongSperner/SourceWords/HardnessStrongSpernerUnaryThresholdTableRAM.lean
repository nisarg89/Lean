import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdInputTableRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdRowBaseRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdRowRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical unary threshold table

The outer row loop computes the two row bases and calls the counted
threshold-cell loop. The full table follows the already written input
prefix, yielding the exact immutable gate arrays of the standalone
`unaryThresholdCircuit M`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdInputTableRAM
open StrongSpernerUnaryThresholdRowBaseRAM
open StrongSpernerUnaryThresholdRowRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerLabelBoolGateLoadRAM

private def rowBase (M k : ℕ) : ℕ :=
  M + 2 * (M + 1) * k

def unaryThresholdTableBody : Com :=
  .seq prepareUnaryThresholdRowBases
    (.seq emitUnaryThresholdRow
      (.assign "unary.row"
        (.add (.var "unary.row") (.lit 1))))

def emitUnaryThresholdCells : Com :=
  .seq (.assign "unary.row" (.lit 0))
    (.while (.lt (.var "unary.row") (.var "unary.row.count")) unaryThresholdTableBody)

private def TableInvariant
    (M : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryThresholdCircuit M
  ρ.vars "unary.row" ≤ M + 1 ∧
    ρ.vars "unary.row.count" = M + 1 ∧
    ρ.vars "unary.threshold.count" = M + 1 ∧
    ρ.vars "unary.M" = M ∧
    ρ.vars "unary.rowStride" = 2 * (M + 1) ∧
    ρ.vars "raw.gate.i" =
      rowBase M (ρ.vars "unary.row") ∧
    LabelBoolGatePrefixes Q
      (rowBase M (ρ.vars "unary.row")) ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryThresholdCells_spec
    (M B : ℕ)
    (hB : 7 < B)
    (hM : M < B)
    (hcount : M + 1 < B)
    (hgateB : unaryDecoderThresholdGates M < B)
    (hrowBounds : ∀ k : Fin (M + 1),
      (2 * (M + 1)) * k.val < B ∧
      thresholdCurrentRowBase M k.val < B ∧
      (2 * (M + 1)) * (k.val - 1) < B ∧
      thresholdPreviousRowBase M k.val < B)
    (hcellBounds : ∀ (k r : Fin (M + 1)),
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
        σ.vars "unary.row.count" = M + 1 ∧
        σ.vars "unary.threshold.count" = M + 1 ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.rowStride" =
          2 * (M + 1) ∧
        σ.vars "raw.gate.i" = M ∧
        LabelBoolGatePrefixes Q M σ)
      emitUnaryThresholdCells
      (fun σ τ =>
        LabelBoolGateArrays Q τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderThresholdGates M ∧
        τ.vars "unary.row" = M + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((14 +
          ((2 + (4 + 40 + 30 + 9) + 4 + 2 +
              (4 + 40 + 30 + 9) + 4 + 4 + 4) *
            (M + 1) + 6) + 4 + 4) *
        (M + 1) + 6) := by
  dsimp
  intro σ ⟨hrowCountσ,
    hthresholdCountσ, hMσ,
    hstrideσ, htargetσ, hprefixσ⟩
  let Q := unaryThresholdCircuit M
  let I := TableInvariant M σ.inp σ.out
  let P := 14 +
    ((2 + (4 + 40 + 30 + 9) + 4 + 2 +
        (4 + 40 + 30 + 9) + 4 + 4 + 4) *
      (M + 1) + 6) + 4
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.row" < M + 1)
      unaryThresholdTableBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.row" =
          ρ.vars "unary.row" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hrowCountρ,
      hthresholdCountρ, hMρ,
      hstrideρ, htargetρ,
      hprefixρ, hinρ, houtρ⟩,
      hlt⟩
    let k : Fin (M + 1) :=
      ⟨ρ.vars "unary.row", hlt⟩
    obtain ⟨hcurrentProduct,
      hcurrent, hpreviousProduct,
      hprevious⟩ := hrowBounds k
    obtain ⟨υ, hrBases, hcurrentυ,
      hpreviousυ, hrowυ,
      harrυ, hinυ, houtυ⟩ :=
      (prepareUnaryThresholdRowBases_spec
        B M k.val (by omega)
        hM (hlt.trans hcount)
        (by
          have h := hgateB
          dsimp [unaryDecoderThresholdGates] at h
          nlinarith)
        hcurrentProduct hcurrent
        hpreviousProduct hprevious)
        ρ ⟨hMρ, hstrideρ, rfl⟩
    have hthresholdCountυ :
        υ.vars "unary.threshold.count" =
          M + 1 := by
      rw [hrBases.frame_var
        "unary.threshold.count" (by decide)]
      exact hthresholdCountρ
    have htargetυ : υ.vars "raw.gate.i" =
        rowBase M k.val := by
      rw [hrBases.frame_var "raw.gate.i"
        (by decide)]
      exact htargetρ
    have hprefixυ : LabelBoolGatePrefixes Q
        (rowBase M k.val) υ := by
      rcases hprefixρ with ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hrBases.frame_arr "label.kind"
          (by decide)]
        exact h0
      · rw [hrBases.frame_arr "label.arg0"
          (by decide)]
        exact h1
      · rw [hrBases.frame_arr "label.arg1"
          (by decide)]
        exact h2
    obtain ⟨ζ, hrRow, hprefixζ,
      htargetζ, _, hinζ, houtζ⟩ :=
      (emitUnaryThresholdRow_spec M B k
        hB hM hcount hgateB
        hprevious hcurrent
        (hcellBounds k))
        υ ⟨hthresholdCountυ,
          by
            change υ.vars "raw.gate.i" = rowBase M k.val
            exact htargetυ,
          hrowυ, hpreviousυ,
          hcurrentυ,
          by
            change LabelBoolGatePrefixes Q (rowBase M k.val) υ
            exact hprefixυ⟩
    change ζ.vars "raw.gate.i" = rowBase M (k.val + 1) at htargetζ
    change LabelBoolGatePrefixes Q (rowBase M (k.val + 1)) ζ at hprefixζ
    have hnextRowB : k.val + 1 < B := by
      omega
    have hrowζ : ζ.vars "unary.row" =
        k.val := by
      rw [hrRow.frame_var "unary.row"
        (by decide)]
      exact hrowυ
    have eRow : (Expr.var "unary.row").evalB B ζ =
        some k.val := by
      simpa [hrowζ] using
        (evalB_var (B := B) (σ := ζ)
          (x := "unary.row")
          (by simpa [hrowζ] using
            hlt.trans hcount))
    have eNext :
        (Expr.add (.var "unary.row")
          (.lit 1)).evalB B ζ =
            some (k.val + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eRow
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hrowζ,
            Bop.apply_add] using hnextRowB))
    let θ := ζ.setVar "unary.row"
      (k.val + 1)
    have hrInc : Run B
        (.assign "unary.row"
          (.add (.var "unary.row") (.lit 1)))
        ζ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have hrBoth := hrBases.seq
      (hrRow.seq hrInc)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "unary.row.count"
          (by decide)]
        exact hrowCountρ
      · rw [hrBoth.frame_var
          "unary.threshold.count" (by decide)]
        exact hthresholdCountρ
      · rw [hrBoth.frame_var "unary.M"
          (by decide)]
        exact hMρ
      · rw [hrBoth.frame_var "unary.rowStride"
          (by decide)]
        exact hstrideρ
      · simpa [θ, rowBase] using htargetζ
      · simpa [θ, rowBase,
          LabelBoolGatePrefixes]
          using hprefixζ
      · simpa [θ, hinζ, hinυ] using hinρ
      · simpa [θ, houtζ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [unaryThresholdTableBody, P, Nat.add_assoc]
        using hrBoth,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.row" ≤ M + 1 :=
    fun _ h => h.1
  have hcount' : ∀ ρ, I ρ →
      ρ.vars "unary.row.count" = M + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.row" "unary.row.count"
      I (M + 1) P hcount hle hcount' hstep
  have hpre : I
      (σ.setVar "unary.row" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hrowCountσ
    · simpa [Env.setVar] using
        hthresholdCountσ
    · simpa [Env.setVar] using hMσ
    · simpa [Env.setVar] using hstrideσ
    · simpa [Env.setVar, rowBase]
        using htargetσ
    · simpa [Env.setVar, rowBase,
        LabelBoolGatePrefixes]
        using hprefixσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, htargetτ,
      hprefixτ, hinτ, houtτ⟩
  have hfinal : rowBase M (M + 1) =
      unaryDecoderThresholdGates M := by
    simp [rowBase,
      unaryDecoderThresholdGates]
    ring
  have hprefixFinal : LabelBoolGatePrefixes Q
      (unaryDecoderThresholdGates M) τ := by
    simpa [hcursorτ, hfinal] using hprefixτ
  exact ⟨τ,
    by simpa [emitUnaryThresholdCells, P]
      using hr,
    labelBoolGatePrefixes_finish Q τ
      hprefixFinal,
    by simpa [hcursorτ, hfinal]
      using htargetτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerUnaryThresholdTableRAM
end FairDivision.FE.Hardness
