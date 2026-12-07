import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateLoadCoreRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateDecode
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Mathlib.Tactic

/-!
# Physical indexed load of one parsed Boolean gate

The paper gadget passes revisit source gates after the entire public
word has been parsed. This fixed three-read command retrieves the tag
and two operands at the current source gate address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRawGateArraysRAM
open StrongSpernerRawDescriptorFinish

theorem loadRawBooleanGate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates)
    (hB : 7 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B) :
    Spec B
      (fun σ =>
        RawSourceDescriptorArrays C σ ∧
        σ.vars "raw.gate.i" = i.val)
      loadRawBooleanGate
      (fun σ τ =>
        RawGateRegisters C i τ ∧
        RawSourceDescriptorArrays C τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      9 := by
  intro σ ⟨⟨hk, ha0, ha1, hout⟩,
    hcursor⟩
  let g := C.circuit.gate i
  have hkB : boolKind g < B :=
    (boolKind_lt_seven g).trans (by omega)
  obtain ⟨ha0B, ha1B⟩ :=
    boolOperands_bounded g hinputs hgates
      (by omega)
  have eKind :
      (Expr.get "raw.kind" (.var "raw.gate.i")).evalB B σ = some (boolKind g) := by
    exact evalRawField i σ "raw.kind"
      (fun j => boolKind (C.circuit.gate j))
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
      (fun j => boolFirstOperand (C.circuit.gate j))
      hgates
    · simpa [υ, firstOperandWords] using ha0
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
      (fun j => boolSecondOperand (C.circuit.gate j))
      hgates
    · simpa [θ, υ, secondOperandWords] using ha1
    · simpa [θ, υ] using hcursor
    · exact ha1B
  let τ := θ.setVar "source.arg1"
    (boolSecondOperand g)
  have rArg1 : Run B
      (.assign "source.arg1"
        (.get "raw.arg1" (.var "raw.gate.i")))
      θ τ 3 := by
    simpa [τ, Expr.size] using Run.assign eArg1
  have hregisters : RawGateRegisters C i τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, θ, υ] using hcursor
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
    · simp [τ, θ, υ, g]
  have harras : RawSourceDescriptorArrays C τ := by
    simpa [RawSourceDescriptorArrays, τ, θ, υ]
      using (show RawSourceDescriptorArrays C σ
        from ⟨hk, ha0, ha1, hout⟩)
  refine ⟨τ, ?_, hregisters,
    harras, ?_, ?_⟩
  · simpa [loadRawBooleanGate] using
      rKind.seq (rArg0.seq rArg1)
  · rfl
  · rfl

end StrongSpernerRawGateLoadRAM
end FairDivision.FE.Hardness
