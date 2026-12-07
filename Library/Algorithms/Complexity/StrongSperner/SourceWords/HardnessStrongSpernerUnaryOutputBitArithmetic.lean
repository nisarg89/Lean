import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryDecoderCircuit
import Mathlib.Tactic

/-!
# Division formula for the unary decoder's output bit

The manuscript decoder uses bit `bit` of `max 1 count - 1`.
Truncated subtraction makes this simply `count - 1`, including the
all-zero input. The physical writer can obtain the bit by a right
shift followed by remainder modulo two.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputBitArithmetic

/-- The all-zero convention agrees with ordinary truncated
subtraction. -/
theorem unaryDecoderCountCoord_numeric
    {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1)) :
    (unaryDecoderCountCoord hM count).val =
      count.val - 1 := by
  unfold unaryDecoderCountCoord
  by_cases hzero : count.val = 0
  · simp [hzero]
  · have hpos : 1 ≤ count.val := by omega
    simp [max_eq_right hpos]

/-- A machine right shift and parity check compute the exact typed
bit used in the Boolean OR-chain gates. -/
theorem unaryDecoderCountBit_division
    {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1))
    (bit : Fin (Nat.size M)) :
    unaryDecoderCountBit hM count bit =
      decide (((count.val - 1) /
        2 ^ bit.val) % 2 = 1) := by
  unfold unaryDecoderCountBit
  rw [BitVec.getLsb,
    BitVec.toNat_ofNatLT,
    unaryDecoderCountCoord_numeric,
    Nat.testBit_eq_decide_div_mod_eq]

/-- The arithmetic expression used by the fixed RAM program. -/
def outputBitRemainder
    (count bit : ℕ) : ℕ :=
  let quotient := (count - 1) / 2 ^ bit
  quotient - 2 * (quotient / 2)

theorem outputBitRemainder_eq_mod
    (count bit : ℕ) :
    outputBitRemainder count bit =
      ((count - 1) / 2 ^ bit) % 2 := by
  unfold outputBitRemainder
  let q := (count - 1) / 2 ^ bit
  have h := Nat.mod_add_div q 2
  change q - 2 * (q / 2) = q % 2
  omega

theorem unaryDecoderCountBit_remainder
    {M : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1))
    (bit : Fin (Nat.size M)) :
    unaryDecoderCountBit hM count bit =
      decide (outputBitRemainder
        count.val bit.val = 1) := by
  rw [unaryDecoderCountBit_division,
    outputBitRemainder_eq_mod]

end StrongSpernerUnaryOutputBitArithmetic
end FairDivision.FE.Hardness
