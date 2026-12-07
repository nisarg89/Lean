import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryFieldRAM
import Mathlib.Tactic

/-!
# Fixed variable-arity operand reader for seven Boolean gate records

After the three-bit kind is read, kinds 1 and 2 have no operands,
kinds 0 and 3 have one, and kinds 4--6 have two. The same finite
command parses all cases with guarded unary readers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateOperandsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryFieldRAM
open StrongSpernerRawGateArraysRAM
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec

/-- Numeric operand count of the exact public gate codec. -/
def boolOperandCount {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → ℕ
  | .input _ => 1
  | .constant _ => 0
  | .negate _ => 1
  | .conj _ _ => 2
  | .disj _ _ => 2
  | .exclusiveOr _ _ => 2

/-- The variable-arity suffix, excluding its three tag bits. -/
def boolOperandBits {inputs gates : ℕ} :
    FairDivision.FE.BoolGate inputs gates → List Bool
  | .input i => unaryFinBits i
  | .constant _ => []
  | .negate i => unaryFinBits i
  | .conj i j => unaryFinBits i ++ unaryFinBits j
  | .disj i j => unaryFinBits i ++ unaryFinBits j
  | .exclusiveOr i j => unaryFinBits i ++ unaryFinBits j

/-- The codec splits into a fixed three-bit tag and this suffix. -/
theorem boolGateBits_tag_operands
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolGateBits g =
      [decide (4 ≤ boolKind g),
        decide (boolKind g % 4 ≥ 2),
        decide (boolKind g % 2 = 1)] ++
      boolOperandBits g := by
  cases g with
  | input i =>
      norm_num [boolGateBits, boolKind, boolOperandBits]
  | constant b =>
      cases b <;> norm_num [boolGateBits, boolKind, boolOperandBits]
  | negate i =>
      norm_num [boolGateBits, boolKind, boolOperandBits]
  | conj i j =>
      norm_num [boolGateBits, boolKind, boolOperandBits, List.append_assoc]
  | disj i j =>
      norm_num [boolGateBits, boolKind, boolOperandBits, List.append_assoc]
  | exclusiveOr i j =>
      norm_num [boolGateBits, boolKind, boolOperandBits, List.append_assoc]

/-- The registers are reset so unused operands have canonical zero
values before the arity branch executes. -/
def clearOperands : Com :=
  .seq (.assign "source.arg0" (.lit 0))
    (.assign "source.arg1" (.lit 0))

/-- The gate-kind arithmetic is already in `source.kind`. -/
def readOperandPayload : Com :=
  .ite (.eq (.var "source.kind") (.lit 1))
    .skip
    (.ite (.eq (.var "source.kind") (.lit 2))
      .skip
      (.seq (readAndSaveUnary "source.arg0")
        (.ite (.lt (.var "source.kind") (.lit 4))
          .skip
          (readAndSaveUnary "source.arg1"))))

/-- The complete fixed operand command. -/
def readGateOperands : Com :=
  .seq clearOperands readOperandPayload

/-- Clearing the two operand registers has exact constant cost and
leaves the input tape and gate-kind register unchanged. -/
theorem clearOperands_spec
    (B k : ℕ) (hkB : k < B) :
    Spec B
      (fun σ => σ.vars "source.kind" = k)
      clearOperands
      (fun σ τ =>
        τ.vars "source.kind" = k ∧
        τ.vars "source.arg0" = 0 ∧
        τ.vars "source.arg1" = 0 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ hkind
  let υ := σ.setVar "source.arg0" 0
  have r0 : Run B (.assign "source.arg0" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  let τ := υ.setVar "source.arg1" 0
  have r1 : Run B (.assign "source.arg1" (.lit 0)) υ τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  refine ⟨τ, by simpa [clearOperands] using r0.seq r1,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [τ, υ] using hkind
  · simp [τ, υ]
  · simp [τ]
  · simp [τ, υ]
  · simp [τ, υ]


private theorem kindEq_eval
    (B k literal : ℕ) (σ : Env)
    (hkB : k < B) (hlB : literal < B)
    (hkind : σ.vars "source.kind" = k) :
    (Cond.eq (.var "source.kind") (.lit literal)).evalB B σ =
      some (decide (k = literal)) := by
  simpa only [Bool.beq_eq_decide_eq, hkind] using
    (evalB_condEq
      (evalB_var (B := B) (x := "source.kind") (σ := σ)
        (by simpa only [hkind] using hkB))
      (evalB_lit hlB))

private theorem kindLt_eval
    (B k literal : ℕ) (σ : Env)
    (hkB : k < B) (hlB : literal < B)
    (hkind : σ.vars "source.kind" = k) :
    (Cond.lt (.var "source.kind") (.lit literal)).evalB B σ =
      some (decide (k < literal)) := by
  simpa [hkind] using
    (evalB_condLt
      (evalB_var (B := B) (x := "source.kind") (σ := σ)
        (by simpa only [hkind] using hkB))
      (evalB_lit hlB))

/-- Kinds one and two consume no operand words. -/
theorem readOperandPayload_zero
    (B k : ℕ) (σ : Env)
    (hB : 8 < B) (hkind : σ.vars "source.kind" = k)
    (hk : k = 1 ∨ k = 2) :
    Run B readOperandPayload σ σ 10 := by
  rcases hk with rfl | rfl
  · have e1 := kindEq_eval B 1 1 σ (by omega)
        (by omega) hkind
    have rskip : Run B Com.skip σ σ 1 := Run.skip
    exact (Run.ite_true
      (by simpa using e1) rskip).mono
        (by norm_num [Cond.size, Expr.size])
  · have e1 := kindEq_eval B 2 1 σ (by omega)
        (by omega) hkind
    have e2 := kindEq_eval B 2 2 σ (by omega)
        (by omega) hkind
    have rskip : Run B Com.skip σ σ 1 := Run.skip
    exact (Run.ite_false
      (by simpa using e1)
      (Run.ite_true (by simpa using e2) rskip)).mono
        (by norm_num [Cond.size, Expr.size])

/-- A kind-zero input or kind-three negation consumes exactly one unary
operand, leaving the second canonical zero register untouched. -/
theorem readOperandPayload_one
    (B k u : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 8 < B) (hkB : k < B)
    (huB : u + 1 < B)
    (hlength :
      (List.replicate u 1 ++ 0 :: tail).length < B)
    (hkind : σ.vars "source.kind" = k)
    (hk1 : k ≠ 1) (hk2 : k ≠ 2)
    (hk4 : k < 4)
    (harg1 : σ.vars "source.arg1" = 0)
    (hin : σ.inp = bitWords (unaryNatBits u) ++ tail)
    (hremaining : σ.vars "input.remaining" =
      (bitWords (unaryNatBits u) ++ tail).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ,
      Run B readOperandPayload σ τ
        (100 * (u + 1) + 36) ∧
      τ.vars "source.kind" = k ∧
      τ.vars "source.arg0" = u ∧
      τ.vars "source.arg1" = 0 ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  obtain ⟨υ, hrRead, harg0υ, hinυ, hremυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    (readAndSaveUnary_spec "source.arg0" B u tail
      (by omega) huB hlength (by decide) (by decide)) σ
      ⟨hin, hremaining, hvalid, hbounded⟩
  have hkindυ : υ.vars "source.kind" = k := by
    rw [hrRead.frame_var "source.kind" (by decide)]
    exact hkind
  have harg1υ : υ.vars "source.arg1" = 0 := by
    rw [hrRead.frame_var "source.arg1" (by decide)]
    exact harg1
  have e1 := kindEq_eval B k 1 σ hkB (by omega) hkind
  have e2 := kindEq_eval B k 2 σ hkB (by omega) hkind
  have e4 := kindLt_eval B k 4 υ hkB (by omega) hkindυ
  have rskip : Run B Com.skip υ υ 1 := Run.skip
  have rthird : Run B
      (.ite (.lt (.var "source.kind") (.lit 4))
        .skip (readAndSaveUnary "source.arg1"))
      υ υ 5 := by
    simpa only [Cond.size, Expr.size] using
      Run.ite_true
        (b := .lt (.var "source.kind") (.lit 4))
        (d := readAndSaveUnary "source.arg1")
        (by simpa only [hk4, decide_true] using e4) rskip
  have rpayload : Run B readOperandPayload σ υ
      (100 * (u + 1) + 29) := by
    have hr := Run.ite_false
      (b := .eq (.var "source.kind") (.lit 1)) (c := .skip)
      (by simpa only [hk1, decide_false] using e1)
      (Run.ite_false
        (b := .eq (.var "source.kind") (.lit 2)) (c := .skip)
        (by simpa only [hk2, decide_false] using e2)
        (hrRead.seq rthird))
    exact hr.mono (by simp only [Cond.size, Expr.size] <;> omega)
  exact ⟨υ, rpayload.mono (by omega), hkindυ,
    harg0υ, harg1υ, hinυ, hremυ,
    hvalidυ, hboundedυ, houtυ⟩


set_option maxHeartbeats 2000000 in
/-- Kinds four through six consume two consecutive unary operands. -/
theorem readOperandPayload_two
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
      Run B readOperandPayload σ τ
        (100 * (u + 1) + 100 * (v + 1) + 60) ∧
      τ.vars "source.kind" = k ∧
      τ.vars "source.arg0" = u ∧
      τ.vars "source.arg1" = v ∧
      τ.inp = tail ∧
      τ.vars "input.remaining" = tail.length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = σ.out := by
  let tailU := bitWords (unaryNatBits v) ++ tail
  have hlengthV :
      (List.replicate v 1 ++ 0 :: tail).length < B := by
    simp only [List.length_append,
      List.length_replicate, List.length_cons] at hlength ⊢
    omega
  obtain ⟨υ, hrU, harg0υ, hinυ, hremυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    (readAndSaveUnary_spec "source.arg0" B u tailU
      (by omega) huB
      (by simpa [tailU, bitWords_unaryNatBits,
        List.append_assoc] using hlength)
      (by decide) (by decide)) σ
      ⟨by simpa [tailU, List.append_assoc] using hin,
        by simpa [tailU, List.append_assoc] using hremaining,
        hvalid, hbounded⟩
  have hkindυ : υ.vars "source.kind" = k := by
    rw [hrU.frame_var "source.kind" (by decide)]
    exact hkind
  obtain ⟨τ, hrV, harg1τ, hinτ, hremτ,
    hvalidτ, hboundedτ, houtτ⟩ :=
    (readAndSaveUnary_spec "source.arg1" B v tail
      (by omega) hvB hlengthV
      (by decide) (by decide)) υ
      ⟨by simpa [tailU] using hinυ,
        by simpa [tailU] using hremυ,
        hvalidυ, hboundedυ⟩
  have hkindτ : τ.vars "source.kind" = k := by
    rw [hrV.frame_var "source.kind" (by decide)]
    exact hkindυ
  have harg0τ : τ.vars "source.arg0" = u := by
    rw [hrV.frame_var "source.arg0" (by decide)]
    exact harg0υ
  have e1 := kindEq_eval B k 1 σ hkB (by omega) hkind
  have e2 := kindEq_eval B k 2 σ hkB (by omega) hkind
  have e4 := kindLt_eval B k 4 υ hkB (by omega) hkindυ
  have rthird : Run B
      (.ite (.lt (.var "source.kind") (.lit 4))
        .skip (readAndSaveUnary "source.arg1"))
      υ τ (4 + (100 * (v + 1) + 16)) := by
    simpa only [Cond.size, Expr.size] using
      Run.ite_false
        (b := .lt (.var "source.kind") (.lit 4)) (c := .skip)
        (by simpa only [show ¬ k < 4 by omega, decide_false] using e4)
        hrV
  have rpayload : Run B readOperandPayload σ τ
      (100 * (u + 1) + 100 * (v + 1) + 44) := by
    have hr := Run.ite_false
      (b := .eq (.var "source.kind") (.lit 1)) (c := .skip)
      (by simpa only [show k ≠ 1 by omega, decide_false] using e1)
      (Run.ite_false
        (b := .eq (.var "source.kind") (.lit 2)) (c := .skip)
        (by simpa only [show k ≠ 2 by omega, decide_false] using e2)
        (hrU.seq rthird))
    exact hr.mono (by simp only [Cond.size, Expr.size] <;> omega)
  exact ⟨τ, rpayload.mono (by omega),
    hkindτ, harg0τ, harg1τ,
    hinτ, hremτ, hvalidτ,
    hboundedτ, houtτ.trans houtυ⟩

end StrongSpernerGateOperandsRAM
end FairDivision.FE.Hardness
