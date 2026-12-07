import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdRowRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdNumericFields
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateStoreRAM
import Mathlib.Tactic

/-!
# Physical input-gate records at the front of a unary decoder

The first `M` decoder gates copy the unary input bits. One fixed
command writes `(kind=0, first=j, second=0)` to the immutable local
decoder bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdInputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdNumericFields
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerRawGateArraysRAM

/-- Three scalar assignments followed by the common triple store. -/
def emitUnaryThresholdInput : Com :=
  .seq (.assign "source.kind" (.lit 0))
    (.seq (.assign "source.arg0"
      (.var "unary.input"))
      (.seq (.assign "source.arg1" (.lit 0))
        storeLabelGateTriple))

theorem emitUnaryThresholdInput_spec
    {M B : ℕ} (j : Fin M)
    (hB : 7 < B)
    (hM : M < B)
    (hgateB : unaryDecoderThresholdGates M < B) :
    let Q := unaryThresholdCircuit M
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.input" = j.val ∧
        LabelBoolGatePrefixes Q j.val σ)
      emitUnaryThresholdInput
      (fun σ τ =>
        LabelBoolGatePrefixes Q (j.val + 1) τ ∧
        τ.vars "raw.gate.i" = j.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + 2 + 2 + 9) := by
  dsimp
  intro σ ⟨hcursorσ, hinputσ,
    hprefixσ⟩
  let Q := unaryThresholdCircuit M
  have hjB : j.val < B := j.isLt.trans hM
  let σ0 := σ.setVar "source.kind" 0
  have hrKind : Run B
      (.assign "source.kind" (.lit 0))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using
      Run.assign
        (evalB_lit (by omega : 0 < B))
  have hinput0 : σ0.vars "unary.input" =
      j.val := by simp [σ0, hinputσ]
  have eInput :
      (Expr.var "unary.input").evalB B σ0 =
        some j.val := by
    simpa [hinput0] using
      (evalB_var (B := B) (σ := σ0)
        (x := "unary.input")
        (by simpa [hinput0] using hjB))
  let σ1 := σ0.setVar "source.arg0" j.val
  have hrFirst : Run B
      (.assign "source.arg0"
        (.var "unary.input"))
      σ0 σ1 2 := by
    simpa [σ1, Expr.size] using
      Run.assign eInput
  let σ2 := σ1.setVar "source.arg1" 0
  have hrSecond : Run B
      (.assign "source.arg1" (.lit 0))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using
      Run.assign
        (evalB_lit (by omega : 0 < B))
  have hcursor2 : σ2.vars "raw.gate.i" =
      j.val := by simp [σ2, σ1, σ0, hcursorσ]
  have hprefix2 : LabelBoolGatePrefixes Q
      j.val σ2 := by
    simpa [σ2, σ1, σ0,
      LabelBoolGatePrefixes]
      using hprefixσ
  have htriple := unaryThresholdInput_triple j
  have hregisters : GenericBoolGateRegisters
      Q (unaryThresholdInputGate j) σ2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [StrongSpernerUnaryGateNumeric.unaryThresholdInputGate_numeric]
        using hcursor2
    · simpa [σ2, σ1, σ0,
        Q, boolKind] using
          (congrArg (fun x => x.1) htriple).symm
    · simpa [σ2, σ1, σ0,
        Q, boolFirstOperand] using
          (congrArg (fun x => x.2.1) htriple).symm
    · simpa [σ2, σ1, σ0,
        Q, boolSecondOperand] using
          (congrArg (fun x => x.2.2) htriple).symm
  obtain ⟨τ, hrStore, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (storeLabelBoolGateTriple_spec Q
      (unaryThresholdInputGate j)
      hB hM hgateB)
      σ2 ⟨hregisters,
        by simpa [StrongSpernerUnaryGateNumeric.unaryThresholdInputGate_numeric]
          using hprefix2⟩
  have hrBefore := hrKind.seq
    (hrFirst.seq hrSecond)
  have hcursorτ : τ.vars "raw.gate.i" =
      j.val := by
    rw [hrStore.frame_var "raw.gate.i"
      (by decide),
      hrBefore.frame_var "raw.gate.i"
        (by decide)]
    exact hcursorσ
  exact ⟨τ,
    by simpa [emitUnaryThresholdInput]
      using hrKind.seq (hrFirst.seq (hrSecond.seq hrStore)),
    by simpa [StrongSpernerUnaryGateNumeric.unaryThresholdInputGate_numeric]
      using hprefixτ,
    hcursorτ,
    by simpa [σ2, σ1, σ0] using hinτ,
    by simpa [σ2, σ1, σ0] using houtτ⟩

end StrongSpernerUnaryThresholdInputRAM
end FairDivision.FE.Hardness
