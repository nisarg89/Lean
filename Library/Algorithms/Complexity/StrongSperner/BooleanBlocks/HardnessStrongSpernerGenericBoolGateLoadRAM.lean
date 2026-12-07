import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolGateMemoryCore
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadCoreRAM
import Mathlib.Tactic

/-!
# Indexed loader for any represented Boolean circuit

The physical command is the same three-read loader used by the public
StrongSperner parser. Only its represented gate array changes. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGenericBoolGateLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawGateLoadRAM
open StrongSpernerGenericBoolGateMemory

theorem loadGenericBoolGate_spec
    {inputs outputs gates B : ℕ}
    (Q : FairDivision.FE.BoolCircuit inputs outputs gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : inputs < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.i" = i.val)
      loadRawBooleanGate
      (fun σ τ =>
        GenericBoolGateRegisters Q i τ ∧
        GenericBoolGateArrays Q τ ∧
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
      (Expr.get "raw.kind" (.var "raw.gate.i")).evalB B σ = some (boolKind g) := by
    exact evalRawField i σ "raw.kind"
      (fun j => boolKind (Q.gate j))
      hgates hk hcursor hkB
  let υ := σ.setVar "source.kind" (boolKind g)
  have rKind : Run B
      (.assign "source.kind"
        (.get "raw.kind" (.var "raw.gate.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using Run.assign eKind
  have eArg0 :
      (Expr.get "raw.arg0" (.var "raw.gate.i")).evalB B υ = some (boolFirstOperand g) := by
    apply evalRawField i υ "raw.arg0"
      (fun j => boolFirstOperand (Q.gate j))
      hgates
    · simpa [υ] using ha0
    · simpa [υ] using hcursor
    · exact ha0B
  let θ := υ.setVar "source.arg0" (boolFirstOperand g)
  have rArg0 : Run B
      (.assign "source.arg0"
        (.get "raw.arg0" (.var "raw.gate.i")))
      υ θ 3 := by
    simpa [θ, Expr.size] using Run.assign eArg0
  have eArg1 :
      (Expr.get "raw.arg1" (.var "raw.gate.i")).evalB B θ = some (boolSecondOperand g) := by
    apply evalRawField i θ "raw.arg1"
      (fun j => boolSecondOperand (Q.gate j))
      hgates
    · simpa [θ, υ] using ha1
    · simpa [θ, υ] using hcursor
    · exact ha1B
  let τ := θ.setVar "source.arg1"
    (boolSecondOperand g)
  have rArg1 : Run B
      (.assign "source.arg1"
        (.get "raw.arg1" (.var "raw.gate.i")))
      θ τ 3 := by
    simpa [τ, Expr.size] using Run.assign eArg1
  have hregisters : GenericBoolGateRegisters Q i τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, θ, υ] using hcursor
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
  have harras : GenericBoolGateArrays Q τ := by
    simpa [GenericBoolGateArrays, τ, θ, υ]
      using (show GenericBoolGateArrays Q σ
        from ⟨hk, ha0, ha1⟩)
  refine ⟨τ, ?_, hregisters,
    harras, ?_, ?_⟩
  · simpa [loadRawBooleanGate] using
      rKind.seq (rArg0.seq rArg1)
  · rfl
  · rfl

end StrongSpernerGenericBoolGateLoadRAM
end FairDivision.FE.Hardness
