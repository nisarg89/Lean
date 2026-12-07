import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryGateNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryLabelCircuit
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Numeric translation of the original StrongSperner gates

After the parallel unary decoder, each original input gate becomes a
Boolean identity gate on the corresponding decoder output. Every
original gate reference receives the decoder gate-count offset.
These formulas are the target of a fixed physical append pass over the
three parsed source columns.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryRawAppendNumeric

open StrongSpernerRawGateArraysRAM
open StrongSpernerUnaryGateNumeric
open StrongSpernerParallelNumericGateArrays

/-- Address of a binary point bit in the parallel decoder's output
gate table. -/
def unaryParallelOutputAddress
    (N M : ℕ) (j : Fin (N * Nat.size M)) : ℕ :=
  let pair := finProdFinEquiv.symm j
  unaryDecoderGates M * pair.1.val +
    unaryDecoderThresholdGates M +
      2 * (M + 1) +
      (M + 1) * pair.2.val + M

theorem unaryParallelOutputAddress_eq
    (N M : ℕ) (hM : 2 ≤ M)
    (j : Fin (N * Nat.size M)) :
    unaryParallelOutputAddress N M j =
      ((parallelUnaryDecoder N M hM).output j).val := by
  let pair := finProdFinEquiv.symm j
  change
    unaryDecoderGates M * pair.1.val +
      unaryDecoderThresholdGates M +
        2 * (M + 1) +
        (M + 1) * pair.2.val + M =
      (finProdFinEquiv
        (pair.1,
          (unaryDecoderCircuit M hM).output pair.2)).val
  rw [finProdFinEquiv_numeric]
  simp [unaryDecoderCircuit,
    unaryDecoderOutputGate_numeric]
  omega

/-- The second circuit's input gate is replaced by a duplicate-input
OR gate; all other kinds keep their source tag. -/
def unaryAppendKind (kind : ℕ) : ℕ :=
  if kind = 0 then 5 else kind

/-- The first operand is either the decoded input-bit gate or a
right-region reference. -/
def unaryAppendFirst
    {N M : ℕ} (hM : 2 ≤ M)
    (ga : ℕ) (g : FairDivision.FE.BoolGate
      (N * Nat.size M) ga) : ℕ :=
  match g with
  | .input j =>
      unaryParallelOutputAddress N M j
  | .constant _ => 0
  | .negate j =>
      N * unaryDecoderGates M + j.val
  | .conj j _ =>
      N * unaryDecoderGates M + j.val
  | .disj j _ =>
      N * unaryDecoderGates M + j.val
  | .exclusiveOr j _ =>
      N * unaryDecoderGates M + j.val

/-- The duplicated input gate repeats its decoder-output address;
constants and NOT gates have no second operand. -/
def unaryAppendSecond
    {N M : ℕ} (hM : 2 ≤ M)
    (ga : ℕ) (g : FairDivision.FE.BoolGate
      (N * Nat.size M) ga) : ℕ :=
  match g with
  | .input j =>
      unaryParallelOutputAddress N M j
  | .constant _ => 0
  | .negate _ => 0
  | .conj _ j =>
      N * unaryDecoderGates M + j.val
  | .disj _ j =>
      N * unaryDecoderGates M + j.val
  | .exclusiveOr _ j =>
      N * unaryDecoderGates M + j.val

theorem unaryAppendKind_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (j : Fin gates) :
    boolKind
      (FairDivision.FE.BoolCircuit.composeRightOperation
        (parallelUnaryDecoder N M hM)
        C.circuit (C.circuit.gate j)) =
      unaryAppendKind
        (boolKind (C.circuit.gate j)) := by
  cases hg : C.circuit.gate j with
  | input _ => rfl
  | constant b => cases b <;> rfl
  | negate _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | exclusiveOr _ _ => rfl

/-- The two public operand columns agree with the finite composition
constructor at every original gate. -/
theorem unaryAppendOperands_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (j : Fin gates) :
    let g := C.circuit.gate j
    let translated :=
      FairDivision.FE.BoolCircuit.composeRightOperation
        (parallelUnaryDecoder N M hM)
        C.circuit g
    boolFirstOperand translated =
      unaryAppendFirst hM gates g ∧
    boolSecondOperand translated =
      unaryAppendSecond hM gates g := by
  dsimp
  cases hg : C.circuit.gate j with
  | input input =>
      simp [FairDivision.FE.BoolCircuit.composeRightOperation,
        unaryAppendFirst, unaryAppendSecond,
        boolFirstOperand, boolSecondOperand,
        FairDivision.FE.BoolCircuit.composeLeftGate,
        finSumFinEquiv_apply_left,
        unaryParallelOutputAddress_eq N M hM input]
  | constant b =>
      cases b <;>
        simp [FairDivision.FE.BoolCircuit.composeRightOperation,
          unaryAppendFirst, unaryAppendSecond,
          boolFirstOperand, boolSecondOperand]
  | negate source =>
      simp [FairDivision.FE.BoolCircuit.composeRightOperation,
        unaryAppendFirst, unaryAppendSecond,
        boolFirstOperand, boolSecondOperand,
        FairDivision.FE.BoolCircuit.composeRightGate,
        finSumFinEquiv_apply_right]
  | conj left right =>
      simp [FairDivision.FE.BoolCircuit.composeRightOperation,
        unaryAppendFirst, unaryAppendSecond,
        boolFirstOperand, boolSecondOperand,
        FairDivision.FE.BoolCircuit.composeRightGate,
        finSumFinEquiv_apply_right]
  | disj left right =>
      simp [FairDivision.FE.BoolCircuit.composeRightOperation,
        unaryAppendFirst, unaryAppendSecond,
        boolFirstOperand, boolSecondOperand,
        FairDivision.FE.BoolCircuit.composeRightGate,
        finSumFinEquiv_apply_right]
  | exclusiveOr left right =>
      simp [FairDivision.FE.BoolCircuit.composeRightOperation,
        unaryAppendFirst, unaryAppendSecond,
        boolFirstOperand, boolSecondOperand,
        FairDivision.FE.BoolCircuit.composeRightGate,
        finSumFinEquiv_apply_right]

end StrongSpernerUnaryRawAppendNumeric
end FairDivision.FE.Hardness
