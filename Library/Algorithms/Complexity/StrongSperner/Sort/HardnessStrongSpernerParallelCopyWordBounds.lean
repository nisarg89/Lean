import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedToParallelRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBooleanOperandBounds
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperSourceSize
import Mathlib.Tactic

/-!
# One polynomial word margin for parallel corrected-label copies

The bound accounts for both finite reference spaces, copy offsets,
and copied table sizes.  No per-copy or per-gate premise remains in
the physical copier's public bounded-word contract.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelCopyWordBounds

open StrongSpernerCorrectedToParallelRAM
open StrongSpernerBooleanOperandBounds
open StrongSpernerRawGateArraysRAM

/-- A tag-independent budget also charges the unused operand branch
of the physical copy dispatcher. -/
def parallelCopyWordBudget
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (q : ℕ) : ℕ :=
  100 * (q + 2) * (N * M + C.correctedUnaryGates + 1)

theorem parallelCopyWordBudget_poly
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (q : ℕ) :
    parallelCopyWordBudget C q ≤
      100 * (q + 2) *
        (N * M + N * (10 * (M + 1) ^ 2 + 4) + gates + 1) := by
  have h := StrongSpernerPaperSourceSize.correctedUnaryGates_le C
  unfold parallelCopyWordBudget
  exact Nat.mul_le_mul_left _ (by omega)

/-- Every copied operand used by the actual physical program follows
from this one word budget. -/
theorem parallelCopyWordBounds_of_budget
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hBudget : parallelCopyWordBudget C q < B) :
    ParallelCopyWordBounds C hM q B := by
  let I := N * M
  let G := C.correctedUnaryGates
  have hmajor :
      10 + (q + 1) * (I + G + 1) + I + G < B := by
    change 100 * (q + 2) * (I + G + 1) < B at hBudget
    nlinarith
  refine {
    wordNine := by omega
    copies := by nlinarith
    inputs := by change I < B; nlinarith
    gateBound := by nlinarith
    copiedInputs := by change (q + 1) * I < B; nlinarith
    copiedGates := by nlinarith
    shiftedOperands := ?_ }
  intro copy i
  have hc : copy.val ≤ q := by omega
  have hI := Nat.mul_le_mul_left I hc
  have hG := Nat.mul_le_mul_left G hc
  have hf := firstOperand_le_sum
    ((C.unaryCorrectedLabelCircuit hM).gate i)
  have hs := secondOperand_le_sum
    ((C.unaryCorrectedLabelCircuit hM).gate i)
  change boolFirstOperand _ ≤ I + G at hf
  change boolSecondOperand _ ≤ I + G at hs
  refine ⟨?_, by nlinarith, ?_, by nlinarith, by nlinarith⟩
  · change I * copy.val < B
    nlinarith
  · change boolFirstOperand ((C.unaryCorrectedLabelCircuit hM).gate i) + I * copy.val < B
    nlinarith

end StrongSpernerParallelCopyWordBounds
end FairDivision.FE.Hardness
