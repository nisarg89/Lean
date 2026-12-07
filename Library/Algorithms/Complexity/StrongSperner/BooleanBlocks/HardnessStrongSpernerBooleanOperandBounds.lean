import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Mathlib.Tactic

/-!
# Uniform numerical bounds for Boolean gate operands

Constants have zero operands; input references and earlier-gate
references are finite addresses.  The common sum bound works before
one decides which reference space a particular tag selects.  It also
covers an empty input or gate space without a positivity premise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBooleanOperandBounds

open StrongSpernerRawGateArraysRAM

theorem firstOperand_le_sum {inputs gates : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates) :
    boolFirstOperand gate ≤ inputs + gates := by
  cases gate <;> simp only [boolFirstOperand]
  all_goals omega

theorem secondOperand_le_sum {inputs gates : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates) :
    boolSecondOperand gate ≤ inputs + gates := by
  cases gate <;> simp only [boolSecondOperand]
  all_goals omega

/-- A reference shifted to a later physical block stays within the
sum of that block's base and its two finite source address spaces. -/
theorem shiftedOperands_le {inputs gates offset : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates) :
    boolFirstOperand gate + offset ≤ inputs + gates + offset ∧
      boolSecondOperand gate + offset ≤ inputs + gates + offset := by
  constructor
  · exact Nat.add_le_add_right (firstOperand_le_sum gate) offset
  · exact Nat.add_le_add_right (secondOperand_le_sum gate) offset

end StrongSpernerBooleanOperandBounds
end FairDivision.FE.Hardness
