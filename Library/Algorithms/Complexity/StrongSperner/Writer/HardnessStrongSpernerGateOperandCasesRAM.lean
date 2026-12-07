import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateOperandsRAM
import Mathlib.Tactic

/-!
# Complete fixed operand reader after a three-bit gate tag

These three physical cases cover the seven public Boolean gate kinds.
They also reset unused fields to zero before the record is written to
its raw descriptor arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateOperandCasesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerUnaryFieldRAM
open StrongSpernerGateOperandsRAM

/-- Either Boolean constant has no operand field. -/
theorem readGateOperands_zero
    (B k : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 8 < B) (hkind : σ.vars "source.kind" = k)
    (hk : k = 1 ∨ k = 2)
    (hin : σ.inp = tail)
    (hremaining : σ.vars "input.remaining" = tail.length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ,
      Run B readGateOperands σ τ 14 ∧
      τ.vars "source.kind" = k ∧
      τ.vars "source.arg0" = 0 ∧
      τ.vars "source.arg1" = 0 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrClear, hkindυ, harg0υ,
    harg1υ, hinυ, houtυ⟩ :=
    (clearOperands_spec B k (by omega)) σ hkind
  have hrPayload := readOperandPayload_zero B k υ hB hkindυ hk
  have hr : Run B readGateOperands σ υ 14 := by
    simpa [readGateOperands] using hrClear.seq hrPayload
  refine ⟨υ, hr, hkindυ, harg0υ, harg1υ,
    ?_, ?_, ?_, ?_, houtυ⟩
  · exact hinυ.trans hin
  · rw [hrClear.frame_var "input.remaining" (by decide)]
    exact hremaining
  · rw [hrClear.frame_var "input.valid" (by decide)]
    exact hvalid
  · exact hr.inpBounded hbounded

/-- Input-wire and negation gates have exactly one unary operand. -/
theorem readGateOperands_one
    (B k u : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 8 < B) (hkB : k < B)
    (huB : u + 1 < B)
    (hlength :
      (List.replicate u 1 ++ 0 :: tail).length < B)
    (hkind : σ.vars "source.kind" = k)
    (hk1 : k ≠ 1) (hk2 : k ≠ 2)
    (hk4 : k < 4)
    (hin : σ.inp = bitWords (unaryNatBits u) ++ tail)
    (hremaining : σ.vars "input.remaining" =
      (bitWords (unaryNatBits u) ++ tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ,
      Run B readGateOperands σ τ
        (100 * (u + 1) + 40) ∧
      τ.vars "source.kind" = k ∧
      τ.vars "source.arg0" = u ∧
      τ.vars "source.arg1" = 0 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrClear, hkindυ, _, harg1υ,
    hinυ, houtυ⟩ :=
    (clearOperands_spec B k hkB) σ hkind
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords (unaryNatBits u) ++ tail).length := by
    rw [hrClear.frame_var "input.remaining" (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hrClear.frame_var "input.valid" (by decide)]
    exact hvalid
  obtain ⟨τ, hrPayload, hkindτ, harg0τ,
    harg1τ, hinτ, hremτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    readOperandPayload_one B k u tail υ hB hkB huB
      hlength hkindυ hk1 hk2 hk4 harg1υ
      (hinυ.trans hin) hremainingυ hvalidυ
      (hrClear.inpBounded hbounded)
  refine ⟨τ, ?_, hkindτ, harg0τ, harg1τ,
    hinτ, hremτ, hvalidτ, hboundedτ, ?_⟩
  · have htime : 4 + (100 * (u + 1) + 36) =
        100 * (u + 1) + 40 := by omega
    simpa only [readGateOperands, htime] using
      hrClear.seq hrPayload
  · exact houtτ.trans houtυ

/-- AND, OR, and XOR gates have two consecutive unary operands. -/
theorem readGateOperands_two
    (B k u v : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 8 < B) (hkB : k < B)
    (huB : u + 1 < B) (hvB : v + 1 < B)
    (hlength :
      (List.replicate u 1 ++ 0 ::
        (List.replicate v 1 ++ 0 :: tail)).length < B)
    (hkind : σ.vars "source.kind" = k)
    (hk4 : 4 ≤ k)
    (hin : σ.inp =
      bitWords (unaryNatBits u) ++
        bitWords (unaryNatBits v) ++ tail)
    (hremaining : σ.vars "input.remaining" =
      (bitWords (unaryNatBits u) ++
        bitWords (unaryNatBits v) ++ tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ,
      Run B readGateOperands σ τ
        (100 * (u + 1) + 100 * (v + 1) + 64) ∧
      τ.vars "source.kind" = k ∧
      τ.vars "source.arg0" = u ∧
      τ.vars "source.arg1" = v ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrClear, hkindυ, _, _,
    hinυ, houtυ⟩ :=
    (clearOperands_spec B k hkB) σ hkind
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords (unaryNatBits u) ++
        bitWords (unaryNatBits v) ++ tail).length := by
    rw [hrClear.frame_var "input.remaining" (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hrClear.frame_var "input.valid" (by decide)]
    exact hvalid
  obtain ⟨τ, hrPayload, hkindτ, harg0τ,
    harg1τ, hinτ, hremτ, hvalidτ,
    hboundedτ, houtτ⟩ :=
    readOperandPayload_two B k u v tail υ
      hB hkB huB hvB hlength hkindυ hk4
      (hinυ.trans hin) hremainingυ hvalidυ
      (hrClear.inpBounded hbounded)
  refine ⟨τ, ?_, hkindτ, harg0τ, harg1τ,
    hinτ, hremτ, hvalidτ, hboundedτ, ?_⟩
  · have htime : 4 + (100 * (u + 1) + 100 * (v + 1) + 60) =
        100 * (u + 1) + 100 * (v + 1) + 64 := by omega
    simpa only [readGateOperands, htime] using
      hrClear.seq hrPayload
  · exact houtτ.trans houtυ

end StrongSpernerGateOperandCasesRAM
end FairDivision.FE.Hardness
