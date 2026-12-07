import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderBoolGateStoreRAM
import Mathlib.Tactic

/-!
# Indexed load of a complete unary decoder Boolean gate

The coordinate-copy pass reads the complete decoder from its
immutable `decoder.*` bank while it writes the corrected unary
`label.*` bank in coordinate-major order.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderBoolGateLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory

def DecoderBoolGateRegisters
    {inputs outputs gates : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates) (σ : Env) : Prop :=
  σ.vars "parallel.gate.i" = i.val ∧
  σ.vars "source.kind" = boolKind (Q.gate i) ∧
  σ.vars "source.arg0" =
    boolFirstOperand (Q.gate i) ∧
  σ.vars "source.arg1" =
    boolSecondOperand (Q.gate i)

def loadDecoderBooleanGate : Com :=
  .seq
    (.assign "source.kind"
      (.get "decoder.kind" (.var "parallel.gate.i")))
    (.seq
      (.assign "source.arg0"
        (.get "decoder.arg0" (.var "parallel.gate.i")))
      (.assign "source.arg1"
        (.get "decoder.arg1" (.var "parallel.gate.i"))))

theorem evalDecoderField
    {gates B : ℕ}
    (i : Fin gates) (σ : Env)
    (a : String) (f : Fin gates → ℕ)
    (hGB : gates < B)
    (harr : σ.arrs a = List.ofFn f)
    (hcursor : σ.vars "parallel.gate.i" = i.val)
    (hvalue : f i < B) :
    (Expr.get a (.var "parallel.gate.i")).evalB B σ =
      some (f i) := by
  have hidx : (Expr.var "parallel.gate.i").evalB B σ =
      some i.val := by
    simpa [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "parallel.gate.i")
        (by simpa [hcursor] using
          i.isLt.trans hGB))
  have hcell : (σ.arrs a)[i.val]? = some (f i) := by
    rw [harr]
    simp [List.getElem?_ofFn, i.isLt]
  exact evalB_get hidx hcell hvalue

theorem loadDecoderBoolGate_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : inputs < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        DecoderBoolGateArrays Q σ ∧
        σ.vars "parallel.gate.i" = i.val)
      loadDecoderBooleanGate
      (fun σ τ =>
        DecoderBoolGateRegisters Q i τ ∧
        DecoderBoolGateArrays Q τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      9 := by
  intro σ ⟨⟨hk, ha0, ha1⟩,
    hcursor⟩
  let g := Q.gate i
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  obtain ⟨ha0B, ha1B⟩ :=
    boolOperands_bounded g hinputs hgates
      (by omega)
  have eKind :
      (Expr.get "decoder.kind" (.var "parallel.gate.i")).evalB B σ = some (boolKind g) := by
    exact evalDecoderField i σ "decoder.kind"
      (fun j => boolKind (Q.gate j))
      hgates hk hcursor hkB
  let υ := σ.setVar "source.kind" (boolKind g)
  have rKind : Run B
      (.assign "source.kind"
        (.get "decoder.kind" (.var "parallel.gate.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using Run.assign eKind
  have eArg0 :
      (Expr.get "decoder.arg0" (.var "parallel.gate.i")).evalB B υ = some (boolFirstOperand g) := by
    apply evalDecoderField i υ "decoder.arg0"
      (fun j => boolFirstOperand (Q.gate j))
      hgates
    · simpa [υ, StrongSpernerGenericBoolGateStoreRAM.genericFirstOperandWords] using ha0
    · simpa [υ] using hcursor
    · exact ha0B
  let θ := υ.setVar "source.arg0" (boolFirstOperand g)
  have rArg0 : Run B
      (.assign "source.arg0"
        (.get "decoder.arg0" (.var "parallel.gate.i")))
      υ θ 3 := by
    simpa [θ, Expr.size] using Run.assign eArg0
  have eArg1 :
      (Expr.get "decoder.arg1" (.var "parallel.gate.i")).evalB B θ = some (boolSecondOperand g) := by
    apply evalDecoderField i θ "decoder.arg1"
      (fun j => boolSecondOperand (Q.gate j))
      hgates
    · simpa [θ, υ, StrongSpernerGenericBoolGateStoreRAM.genericSecondOperandWords] using ha1
    · simpa [θ, υ] using hcursor
    · exact ha1B
  let τ := θ.setVar "source.arg1"
    (boolSecondOperand g)
  have rArg1 : Run B
      (.assign "source.arg1"
        (.get "decoder.arg1" (.var "parallel.gate.i")))
      θ τ 3 := by
    simpa [τ, Expr.size] using Run.assign eArg1
  have hregisters : DecoderBoolGateRegisters Q i τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, θ, υ] using hcursor
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
  have harras : DecoderBoolGateArrays Q τ := by
    simpa [DecoderBoolGateArrays, τ, θ, υ]
      using (show DecoderBoolGateArrays Q σ
        from ⟨hk, ha0, ha1⟩)
  refine ⟨τ, ?_, hregisters,
    harras, ?_, ?_⟩
  · simpa [loadDecoderBooleanGate] using
      rKind.seq (rArg0.seq rArg1)
  · rfl
  · rfl

end StrongSpernerDecoderBoolGateLoadRAM
end FairDivision.FE.Hardness
