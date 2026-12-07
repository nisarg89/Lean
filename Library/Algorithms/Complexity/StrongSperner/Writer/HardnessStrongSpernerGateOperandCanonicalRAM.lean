import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateOperandCasesRAM
import Mathlib.Tactic

/-!
# Canonical physical operand parsing for every Boolean gate kind

The same fixed command consumes exactly the variable-arity suffix of
all seven public gate records. The bound is linear in the unary record
length.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateOperandCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerUnaryFieldRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerGateOperandsRAM
open StrongSpernerGateOperandCasesRAM

/-- A single coarse record budget for zero, one, and two unary operands. -/
def operandRecordBudget (bits : List Bool) : ℕ :=
  400 * (bits.length + 1) + 100

/-- The fixed physical reader agrees with every typed record's operand
suffix; all unused operand registers remain canonical zero. -/
theorem readGateOperands_canonical
    {inputs gates B : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates)
    (tail : List ℕ)
    (hB : 8 < B)
    (hinputs : inputs < B)
    (hgates : gates < B)
    (hlength :
      (bitWords (boolOperandBits g) ++ tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = boolKind g ∧
        σ.inp = bitWords (boolOperandBits g) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (boolOperandBits g) ++ tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readGateOperands
      (fun σ τ =>
        τ.vars "source.kind" = boolKind g ∧
        τ.vars "source.arg0" = boolFirstOperand g ∧
        τ.vars "source.arg1" = boolSecondOperand g ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (operandRecordBudget (boolOperandBits g)) := by
  intro σ ⟨hkind, hin, hremaining, hvalid, hbounded⟩
  cases g with
  | input i =>
      obtain ⟨τ, hr, hk, h0, h1, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
        readGateOperands_one B 0 i.val tail σ hB
          (by omega) (by omega)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords_unaryNatBits] using hlength)
          (by simpa [boolKind] using hkind)
          (by decide) (by decide) (by decide)
          (by simpa [boolOperandBits, unaryFinBits] using hin)
          (by simpa [boolOperandBits, unaryFinBits] using hremaining)
          hvalid hbounded
      refine ⟨τ, hr.mono (by
        simp [operandRecordBudget,
          boolOperandBits, unaryFinBits,
          unaryNatBits]
        omega), ?_, ?_, ?_, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using hk
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h0
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h1
  | constant b =>
      cases b with
      | false =>
          obtain ⟨τ, hr, hk, h0, h1, hinτ,
            hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
            readGateOperands_zero B 1 tail σ hB
              (by simpa [boolKind] using hkind)
              (Or.inl rfl)
              (by simpa [boolOperandBits, bitWords] using hin)
              (by simpa [boolOperandBits, bitWords] using hremaining)
              hvalid hbounded
          refine ⟨τ, hr.mono (by
            simp [operandRecordBudget, boolOperandBits]),
            ?_, ?_, ?_, hinτ, hremτ,
            hvalidτ, hboundedτ, houtτ⟩
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using hk
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using h0
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using h1
      | true =>
          obtain ⟨τ, hr, hk, h0, h1, hinτ,
            hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
            readGateOperands_zero B 2 tail σ hB
              (by simpa [boolKind] using hkind)
              (Or.inr rfl)
              (by simpa [boolOperandBits, bitWords] using hin)
              (by simpa [boolOperandBits, bitWords] using hremaining)
              hvalid hbounded
          refine ⟨τ, hr.mono (by
            simp [operandRecordBudget, boolOperandBits]),
            ?_, ?_, ?_, hinτ, hremτ,
            hvalidτ, hboundedτ, houtτ⟩
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using hk
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using h0
          · simpa [boolKind, boolFirstOperand,
              boolSecondOperand] using h1
  | negate i =>
      obtain ⟨τ, hr, hk, h0, h1, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
        readGateOperands_one B 3 i.val tail σ hB
          (by omega) (by omega)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords_unaryNatBits] using hlength)
          (by simpa [boolKind] using hkind)
          (by decide) (by decide) (by decide)
          (by simpa [boolOperandBits, unaryFinBits] using hin)
          (by simpa [boolOperandBits, unaryFinBits] using hremaining)
          hvalid hbounded
      refine ⟨τ, hr.mono (by
        simp [operandRecordBudget,
          boolOperandBits, unaryFinBits,
          unaryNatBits]
        omega), ?_, ?_, ?_, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using hk
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h0
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h1
  | conj i j =>
      obtain ⟨τ, hr, hk, h0, h1, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
        readGateOperands_two B 4 i.val j.val tail σ hB
          (by omega) (by omega) (by omega)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, unaryNatBits, List.map_append,
            List.append_assoc, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using hlength)
          (by simpa [boolKind] using hkind)
          (by decide)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc] using hin)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc,
            Nat.add_assoc] using hremaining)
          hvalid hbounded
      refine ⟨τ, hr.mono (by
        simp [operandRecordBudget, boolOperandBits,
          unaryFinBits, unaryNatBits]
        omega), ?_, ?_, ?_, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using hk
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h0
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h1
  | disj i j =>
      obtain ⟨τ, hr, hk, h0, h1, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
        readGateOperands_two B 5 i.val j.val tail σ hB
          (by omega) (by omega) (by omega)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, unaryNatBits, List.map_append,
            List.append_assoc, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using hlength)
          (by simpa [boolKind] using hkind)
          (by decide)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc] using hin)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc,
            Nat.add_assoc] using hremaining)
          hvalid hbounded
      refine ⟨τ, hr.mono (by
        simp [operandRecordBudget, boolOperandBits,
          unaryFinBits, unaryNatBits]
        omega), ?_, ?_, ?_, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using hk
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h0
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h1
  | exclusiveOr i j =>
      obtain ⟨τ, hr, hk, h0, h1, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩ :=
        readGateOperands_two B 6 i.val j.val tail σ hB
          (by omega) (by omega) (by omega)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, unaryNatBits, List.map_append,
            List.append_assoc, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using hlength)
          (by simpa [boolKind] using hkind)
          (by decide)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc] using hin)
          (by simpa [boolOperandBits, unaryFinBits,
            bitWords, List.map_append, List.append_assoc,
            Nat.add_assoc] using hremaining)
          hvalid hbounded
      refine ⟨τ, hr.mono (by
        simp [operandRecordBudget, boolOperandBits,
          unaryFinBits, unaryNatBits]
        omega), ?_, ?_, ?_, hinτ,
        hremτ, hvalidτ, hboundedτ, houtτ⟩
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using hk
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h0
      · simpa [boolKind, boolFirstOperand,
          boolSecondOperand] using h1

end StrongSpernerGateOperandCanonicalRAM
end FairDivision.FE.Hardness
