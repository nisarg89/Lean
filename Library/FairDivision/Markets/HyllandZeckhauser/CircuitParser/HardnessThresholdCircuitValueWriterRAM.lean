import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeAnswerAllWordFinal
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM

/-!
# Two-bit physical writer for a decoded Pure-Circuit wire

The threshold-to-circuit answer postprocessor emits one of the three
legal two-bit Pure-Circuit records per original wire. This module closes
the final output instruction after the rational comparisons have
selected the record. The parser, indexed rational load, comparisons,
and counted wire traversal are separate machine obligations. In
particular, the writer here is not by itself an `FPn` certificate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitValueWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- The two output bits in the public Pure-Circuit value code. -/
def firstBit : PureValue → Bool
  | .zero => false
  | .one => false
  | .garbage => true

def secondBit : PureValue → Bool
  | .zero => false
  | .one => true
  | .garbage => false

theorem pureValueBits_eq_pair (v : PureValue) :
    pureValueBits v = [firstBit v, secondBit v] := by
  cases v <;> rfl

/-- Two physical output instructions, reading the already classified
wire value from natural registers. -/
def writeClassifiedValue : Com :=
  .seq (.write (.var "circuit.value.bit0"))
    (.write (.var "circuit.value.bit1"))

/-- Exact output and instruction count for one classified wire. The
producer of the two bit registers must establish the displayed input
contract; no semantic classification is assumed by this leaf. -/
theorem writeClassifiedValue_spec (B : ℕ)
    (hB : 1 < B) (v : PureValue) :
    Spec B
      (fun σ =>
        σ.vars "circuit.value.bit0" = bitWord (firstBit v) ∧
        σ.vars "circuit.value.bit1" = bitWord (secondBit v))
      writeClassifiedValue
      (fun σ τ =>
        τ.out = σ.out ++ bitWords (pureValueBits v))
      4 := by
  intro σ ⟨hbit0, hbit1⟩
  have h0B : bitWord (firstBit v) < B := by
    cases v <;> simp [firstBit, bitWord] <;> omega
  have h1B : bitWord (secondBit v) < B := by
    cases v <;> simp [secondBit, bitWord] <;> omega
  have e0 : (Expr.var "circuit.value.bit0").evalB B σ =
      some (bitWord (firstBit v)) := by
    simpa only [hbit0] using
      (evalB_var (B := B) (σ := σ)
        (x := "circuit.value.bit0") (by simpa [hbit0] using h0B))
  let υ : Env :=
    {σ with out := σ.out ++ [bitWord (firstBit v)]}
  have r0 : Run B (.write (.var "circuit.value.bit0")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.write e0
  have e1 : (Expr.var "circuit.value.bit1").evalB B υ =
      some (bitWord (secondBit v)) := by
    have hυB : υ.vars "circuit.value.bit1" < B := by
      simpa [υ, hbit1] using h1B
    simpa [υ, hbit1] using
      (evalB_var (B := B) (σ := υ)
        (x := "circuit.value.bit1") hυB)
  let τ : Env :=
    {υ with out := υ.out ++ [bitWord (secondBit v)]}
  have r1 : Run B (.write (.var "circuit.value.bit1")) υ τ 2 := by
    simpa [τ, Expr.size] using Run.write e1
  refine ⟨τ, by simpa [writeClassifiedValue] using r0.seq r1, ?_⟩
  simp [τ, υ, bitWords, pureValueBits_eq_pair v,
    List.append_assoc]

end CircuitValueWriterRAM
end FairDivision.FE.Hardness
