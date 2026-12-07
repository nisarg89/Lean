import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderToCorrectedLabelRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBooleanOperandBounds
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSourceSize
import Mathlib.Tactic

/-!
# One polynomial word margin for the physical corrected-label table

All decoder copies, original Boolean operands, exact-count references,
and boundary-correction references fit a single parameter budget.
Thus the public source implementation does not ask its caller for a
separate proof about every descriptor address.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedLabelWordBounds

open StrongSpernerDecoderToCorrectedLabelRAM
open StrongSpernerBooleanOperandBounds
open StrongSpernerRawGateArraysRAM
open StrongSpernerCorrectedBoundaryNumeric

/-- The factor covers both possible operand spaces before the gate
tag dispatch and all intermediate boundary-reference additions. -/
def correctedLabelWordBudget (N M gates : ℕ) : ℕ :=
  100 * (N + 1) * (unaryDecoderGates M + M + gates + 1)

theorem correctedLabelWordBudget_poly (N M gates : ℕ) :
    correctedLabelWordBudget N M gates ≤
      100 * (N + 1) *
        (10 * (M + 1) ^ 2 + M + gates + 1) := by
  unfold correctedLabelWordBudget
  exact Nat.mul_le_mul_left _
    (by have h := StrongSpernerPaperSourceSize.unaryDecoderGates_le M
        omega)

theorem correctedLabelWordBounds_of_budget
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hBudget : correctedLabelWordBudget N M gates < B) :
    CorrectedLabelWordBounds C hM B := by
  let D := unaryDecoderGates M
  have hsize : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hbinary : N * Nat.size M ≤ N * M :=
    Nat.mul_le_mul_left N hsize
  have hthreshold : unaryDecoderThresholdGates M ≤ D := by
    dsimp [D, unaryDecoderGates]
    omega
  have hmajor : 20 + 2 * N * (D + M + gates + 1) +
      10 * (D + M + gates + 1) < B := by
    dsimp [correctedLabelWordBudget] at hBudget
    change 100 * (N + 1) * (D + M + gates + 1) < B at hBudget
    nlinarith
  have hCopyD (copy : Fin N) : D * copy.val ≤ N * D := by
    have h := Nat.mul_le_mul_left D (Nat.le_of_lt copy.isLt)
    nlinarith
  have hCopyM (copy : Fin N) : M * copy.val ≤ N * M := by
    have h := Nat.mul_le_mul_left M (Nat.le_of_lt copy.isLt)
    nlinarith
  have hCopyFour (copy : Fin N) : 4 * copy.val ≤ 4 * N := by
    exact Nat.mul_le_mul_left 4 (Nat.le_of_lt copy.isLt)
  refine {
    wordNine := by omega
    coordinate := by nlinarith
    unary := by nlinarith
    binaryInputs := by nlinarith
    unaryInputs := by nlinarith
    decoder := by nlinarith
    rawBaseBound := by nlinarith
    gateBound := by nlinarith
    boundaryBase := by nlinarith
    fourN := by nlinarith
    corrected := by dsimp [D] at *; nlinarith
    threshold := by nlinarith
    twiceM := by nlinarith
    decoderShift := ?_
    originalOperands := ?_
    boundaryCells := ?_ }
  · intro copy i
    have hcD := hCopyD copy
    have hcM := hCopyM copy
    have hf := firstOperand_le_sum ((unaryDecoderCircuit M hM).gate i)
    have hs := secondOperand_le_sum ((unaryDecoderCircuit M hM).gate i)
    change boolFirstOperand _ ≤ M + D at hf
    change boolSecondOperand _ ≤ M + D at hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      change _ < B <;> nlinarith
  · intro i
    have hf := firstOperand_le_sum (C.circuit.gate i)
    have hs := secondOperand_le_sum (C.circuit.gate i)
    change boolFirstOperand _ ≤ N * Nat.size M + gates at hf
    change boolSecondOperand _ ≤ N * Nat.size M + gates at hs
    constructor <;> change _ + N * D < B <;> nlinarith
  · intro coordinate
    have hcD := hCopyD coordinate
    have hcFour := hCopyFour coordinate
    have hout : (C.circuit.output coordinate).val < gates :=
      (C.circuit.output coordinate).isLt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try dsimp [exactReference, boundaryReference]
      change _ < B
      nlinarith

end StrongSpernerCorrectedLabelWordBounds
end FairDivision.FE.Hardness
