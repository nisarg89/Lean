import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelCircuit
import Mathlib.Tactic

/-!
# Exact numeric columns for parallel Boolean gate copies

A physical copy pass can read one corrected unary gate triple and
write it at each copy-major address. The kind stays unchanged; input
operands gain the input-copy offset and gate references gain the gate-
copy offset. Unused operand cells remain zero.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelNumericGateArrays

open StrongSpernerRawGateArraysRAM

/-- The numeric record's first operand after placing a gate in a copy. -/
def parallelFirstOperand
    (inputs gates copy kind operand : ℕ) : ℕ :=
  if kind = 0 then operand + inputs * copy
  else if kind < 3 then 0
  else operand + gates * copy

/-- The numeric record's second operand after placing a gate in a copy. -/
def parallelSecondOperand
    (gates copy kind operand : ℕ) : ℕ :=
  if kind < 4 then 0
  else operand + gates * copy

theorem finProdFinEquiv_numeric
    {K count : ℕ} (copy : Fin K) (j : Fin count) :
    (finProdFinEquiv (copy, j)).val =
      j.val + count * copy.val := by
  rfl

theorem parallelBoolGate_kind
    {K inputs gates : ℕ}
    (copy : Fin K)
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolKind (parallelBoolGate copy g) =
      boolKind g := by
  cases g with
  | input _ => rfl
  | constant b => cases b <;> rfl
  | negate _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | exclusiveOr _ _ => rfl

theorem parallelBoolGate_firstOperand
    {K inputs gates : ℕ}
    (copy : Fin K)
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolFirstOperand (parallelBoolGate copy g) =
      parallelFirstOperand inputs gates copy.val
        (boolKind g) (boolFirstOperand g) := by
  cases g with
  | input j =>
      simp [parallelBoolGate, boolFirstOperand,
        boolKind, parallelFirstOperand,
        finProdFinEquiv_numeric]
  | constant b =>
      cases b <;>
        simp [parallelBoolGate, boolFirstOperand,
          boolKind, parallelFirstOperand]
  | negate j =>
      simp [parallelBoolGate, boolFirstOperand,
        boolKind, parallelFirstOperand,
        finProdFinEquiv_numeric]
  | conj j k =>
      simp [parallelBoolGate, boolFirstOperand,
        boolKind, parallelFirstOperand,
        finProdFinEquiv_numeric]
  | disj j k =>
      simp [parallelBoolGate, boolFirstOperand,
        boolKind, parallelFirstOperand,
        finProdFinEquiv_numeric]
  | exclusiveOr j k =>
      simp [parallelBoolGate, boolFirstOperand,
        boolKind, parallelFirstOperand,
        finProdFinEquiv_numeric]

theorem parallelBoolGate_secondOperand
    {K inputs gates : ℕ}
    (copy : Fin K)
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolSecondOperand (parallelBoolGate copy g) =
      parallelSecondOperand gates copy.val
        (boolKind g) (boolSecondOperand g) := by
  cases g with
  | input j =>
      simp [parallelBoolGate, boolSecondOperand,
        boolKind, parallelSecondOperand]
  | constant b =>
      cases b <;>
        simp [parallelBoolGate, boolSecondOperand,
          boolKind, parallelSecondOperand]
  | negate j =>
      simp [parallelBoolGate, boolSecondOperand,
        boolKind, parallelSecondOperand]
  | conj j k =>
      simp [parallelBoolGate, boolSecondOperand,
        boolKind, parallelSecondOperand,
        finProdFinEquiv_numeric]
  | disj j k =>
      simp [parallelBoolGate, boolSecondOperand,
        boolKind, parallelSecondOperand,
        finProdFinEquiv_numeric]
  | exclusiveOr j k =>
      simp [parallelBoolGate, boolSecondOperand,
        boolKind, parallelSecondOperand,
        finProdFinEquiv_numeric]

theorem parallelBoolCircuit_columns
    {K inputs outputs gates : ℕ}
    (C : FairDivision.FE.BoolCircuit inputs outputs gates)
    (copy : Fin K) (i : Fin gates) :
    let address := finProdFinEquiv (copy, i)
    boolKind ((parallelBoolCircuit K C).gate address) =
        boolKind (C.gate i) ∧
    boolFirstOperand
        ((parallelBoolCircuit K C).gate address) =
      parallelFirstOperand inputs gates copy.val
        (boolKind (C.gate i))
        (boolFirstOperand (C.gate i)) ∧
    boolSecondOperand
        ((parallelBoolCircuit K C).gate address) =
      parallelSecondOperand gates copy.val
        (boolKind (C.gate i))
        (boolSecondOperand (C.gate i)) := by
  dsimp
  simp only [parallelBoolCircuit,
    Equiv.symm_apply_apply]
  exact ⟨parallelBoolGate_kind copy (C.gate i),
    parallelBoolGate_firstOperand copy (C.gate i),
    parallelBoolGate_secondOperand copy (C.gate i)⟩

end StrongSpernerParallelNumericGateArrays
end FairDivision.FE.Hardness
