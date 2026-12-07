import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderOutputMapTableRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelOperandShiftRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed source-gate translation into the unary label bank

For an original input gate, the program loads the corresponding
parallel decoder output from the physical map, then writes a
duplicate-input OR record. Other gate kinds use the fixed reference
shift already used by the parallel gate copier.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawAppendFieldsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerParallelOperandShiftRAM
open StrongSpernerParallelNumericGateArrays

private def putTranslatedInput : Com :=
  .seq
    (.assign "source.inputGate"
      (.get "unary.decoderOutput"
        (.var "source.arg0")))
    (.seq (.assign "source.kind" (.lit 5))
      (.seq
        (.assign "source.arg0"
          (.var "source.inputGate"))
        (.assign "source.arg1"
          (.var "source.inputGate"))))

/-- This command has no circuit-dependent branch count. -/
def translateRawAppendFields : Com :=
  .ite (.eq (.var "source.kind") (.lit 0))
    putTranslatedInput shiftParallelOperands

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

private theorem putTranslatedInput_spec
    (N M B arg0 mapped : ℕ)
    (hB : 7 < B)
    (harg0B : arg0 < B)
    (hmappedB : mapped < B)
    (σ : Env)
    (harg0 : σ.vars "source.arg0" = arg0)
    (hmap : σ.arrs "unary.decoderOutput" =
      decoderOutputWords N M)
    (hcell : (decoderOutputWords N M)[arg0]? =
      some mapped) :
    ∃ τ, Run B putTranslatedInput σ τ 9 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (5, mapped, mapped) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have eLookup :
      (Expr.get "unary.decoderOutput"
        (.var "source.arg0")).evalB B σ =
          some mapped := by
    apply evalB_get
      (evalVar σ "source.arg0" arg0
        harg0B harg0)
    · simpa [hmap] using hcell
    · exact hmappedB
  let σ1 := σ.setVar "source.inputGate" mapped
  have rLookup : Run B
      (.assign "source.inputGate"
        (.get "unary.decoderOutput"
          (.var "source.arg0")))
      σ σ1 3 := by
    simpa [σ1, Expr.size] using
      Run.assign eLookup
  let σ2 := σ1.setVar "source.kind" 5
  have rKind : Run B
      (.assign "source.kind" (.lit 5))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using
      Run.assign (evalB_lit
        (by omega : 5 < B))
  have eMapped0 :
      (Expr.var "source.inputGate").evalB B σ2 = some mapped :=
    evalVar σ2 "source.inputGate"
      mapped hmappedB
      (by simp [σ2, σ1])
  let σ3 := σ2.setVar "source.arg0" mapped
  have rFirst : Run B
      (.assign "source.arg0"
        (.var "source.inputGate"))
      σ2 σ3 2 := by
    simpa [σ3, Expr.size] using
      Run.assign eMapped0
  have eMapped1 :
      (Expr.var "source.inputGate").evalB B σ3 = some mapped :=
    evalVar σ3 "source.inputGate"
      mapped hmappedB
      (by simp [σ3, σ2, σ1])
  let τ := σ3.setVar "source.arg1" mapped
  have rSecond : Run B
      (.assign "source.arg1"
        (.var "source.inputGate"))
      σ3 τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign eMapped1
  exact ⟨τ,
    by simpa [putTranslatedInput] using
      rLookup.seq (rKind.seq
        (rFirst.seq rSecond)),
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1]⟩

/-- Exact fixed-command behavior on an already decoded public gate
record with the canonical unused-zero operands supplied by the typed gate
loader. The `mapped` premise is used only by input gates. -/
theorem translateRawAppendFields_spec
    (N M B rawBase kind arg0 arg1 mapped : ℕ)
    (hB : 7 < B)
    (hkind : kind < 7)
    (hcanonical0 : kind ≠ 0 → kind < 3 → arg0 = 0)
    (hcanonical1 : kind < 4 → arg1 = 0)
    (harg0B : arg0 < B)
    (harg1B : arg1 < B)
    (hrawBaseB : rawBase < B)
    (hmappedB : mapped < B)
    (hgateSum0B : arg0 + rawBase < B)
    (hgateSum1B : arg1 + rawBase < B)
    (hcell : kind = 0 →
      (decoderOutputWords N M)[arg0]? =
        some mapped) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = kind ∧
        σ.vars "source.arg0" = arg0 ∧
        σ.vars "source.arg1" = arg1 ∧
        σ.vars "parallel.inputOffset" = 0 ∧
        σ.vars "parallel.gateOffset" = rawBase ∧
        σ.arrs "unary.decoderOutput" =
          decoderOutputWords N M)
      translateRawAppendFields
      (fun σ τ =>
        (τ.vars "source.kind",
         τ.vars "source.arg0",
         τ.vars "source.arg1") =
          (if kind = 0 then
            (5, mapped, mapped)
          else
            (kind,
             parallelFirstOperand 0 rawBase 1
               kind arg0,
             parallelSecondOperand rawBase 1
               kind arg1)) ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  intro σ ⟨hKindσ, hArg0σ,
    hArg1σ, hInputOffsetσ,
    hGateOffsetσ, hMapσ⟩
  have eCond :
      (Cond.eq (.var "source.kind")
        (.lit 0)).evalB B σ =
          some (decide (kind = 0)) := by
    simpa only [Bool.beq_eq_decide_eq] using
      (evalB_condEq
        (evalVar σ "source.kind" kind
          (by omega) hKindσ)
        (evalB_lit (B := B) (σ := σ) (by omega : 0 < B)))
  by_cases hInput : kind = 0
  · obtain ⟨τ, hr, hFields,
      hArr, hin, hout⟩ :=
      putTranslatedInput_spec N M B
        arg0 mapped hB harg0B
        hmappedB σ hArg0σ hMapσ
        (hcell hInput)
    have hrun : Run B translateRawAppendFields
        σ τ 30 := by
      exact (Run.ite_true
        (by simpa [hInput] using eCond)
        hr).mono
          (by simp [translateRawAppendFields,
            Cond.size] <;> omega)
    exact ⟨τ, hrun,
      by simpa [hInput] using hFields,
      hArr, hin, hout⟩
  · obtain ⟨τ, hr, hk,
      ha0, ha1, hArr,
      hin, hout⟩ :=
      (shiftParallelOperands_spec
        B 0 rawBase 1 kind arg0 arg1
        hB hkind hcanonical0 hcanonical1 harg0B harg1B
        (by omega) (by simpa only [Nat.mul_one] using hrawBaseB)
        (by simpa using harg0B)
        (by simpa only [Nat.mul_one] using hgateSum0B)
        (by simpa only [Nat.mul_one] using hgateSum1B))
        σ ⟨hKindσ, hArg0σ,
          hArg1σ, hInputOffsetσ,
          by simpa only [Nat.mul_one] using hGateOffsetσ⟩
    have hrun : Run B translateRawAppendFields
        σ τ 30 := by
      exact (Run.ite_false
        (by simpa [hInput] using eCond)
        hr).mono
          (by simp [translateRawAppendFields,
            Cond.size] <;> omega)
    exact ⟨τ, hrun,
      by simp [hInput, hk, ha0, ha1],
      hArr, hin, hout⟩

end StrongSpernerRawAppendFieldsRAM
end FairDivision.FE.Hardness
