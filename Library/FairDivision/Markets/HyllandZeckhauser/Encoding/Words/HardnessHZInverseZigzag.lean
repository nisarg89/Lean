import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackFinishRAM
import Lax109476Proofs.RamRational

/-!
# Inverse zigzag bridge for arbitrary HZ rational answer words

The numerator track decodes to a natural number under Mathlib's public
encoding. These lemmas recover the sign and magnitude needed by the Lax
rational register interface. They cover the even, odd, and zero-denominator
cases; no canonicality assumption is made on the input bits.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZInverseZigzag

open Lax109476Proofs.RamRational

/-- One parity bit and half of the decoded natural give the sign and
absolute numerator. -/
def zigzagSign (n : ℕ) : ℕ := n % 2

def zigzagMagnitude (n : ℕ) : ℕ := n / 2 + n % 2

/-- Mathlib's inverse equivalence uses nonnegative integers for even codes
and negative integers for odd codes. -/
theorem intEquivNat_symm_even
    (n : ℕ) (h : n % 2 = 0) :
    Equiv.intEquivNat.symm n = (n / 2 : ℤ) := by
  have hdiv := Nat.mod_add_div n 2
  have hencode :
      Equiv.intEquivNat (n / 2 : ℤ) = n := by
    change 2 * (n / 2) = n
    omega
  calc
    Equiv.intEquivNat.symm n =
        Equiv.intEquivNat.symm
          (Equiv.intEquivNat (n / 2 : ℤ)) := by rw [hencode]
    _ = (n / 2 : ℤ) := Equiv.symm_apply_apply _ _

theorem intEquivNat_symm_odd
    (n : ℕ) (h : n % 2 = 1) :
    Equiv.intEquivNat.symm n = Int.negSucc (n / 2) := by
  have hdiv := Nat.mod_add_div n 2
  have hencode :
      Equiv.intEquivNat (Int.negSucc (n / 2)) = n := by
    change 2 * (n / 2) + 1 = n
    omega
  calc
    Equiv.intEquivNat.symm n =
        Equiv.intEquivNat.symm
          (Equiv.intEquivNat (Int.negSucc (n / 2))) := by
            rw [hencode]
    _ = Int.negSucc (n / 2) := Equiv.symm_apply_apply _ _

/-- The sign register is always Boolean and the magnitude fits below
`n + 1`, which is enough for the same machine-word bound as decoding. -/
theorem zigzag_register_bounds (n : ℕ) :
    zigzagSign n ≤ 1 ∧
    zigzagMagnitude n ≤ n + 1 := by
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div n 2
  unfold zigzagSign zigzagMagnitude
  omega

/-- The direct rational decoder is represented by the recovered sign,
magnitude, and denominator registers. -/
theorem fractionValue_inverseZigzag
    (n d : ℕ) :
    fractionValue (zigzagSign n)
      (zigzagMagnitude n) d =
      mkRat (Equiv.intEquivNat.symm n) d := by
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with
    heven | hodd
  · have hEven : Equiv.intEquivNat.symm n = ((n / 2 : ℕ) : ℤ) :=
      (intEquivNat_symm_even n heven).trans (Int.natCast_ediv n 2).symm
    rw [hEven]
    simp [zigzagSign, zigzagMagnitude,
      heven, fractionValue, Rat.mkRat_eq_div, -Int.natCast_ediv]
  · rw [intEquivNat_symm_odd n hodd]
    simp [zigzagSign, zigzagMagnitude,
      hodd, fractionValue, Rat.mkRat_eq_div,
      Int.negSucc_eq, -Int.natCast_ediv]

/-- A zero denominator produces the zero rational under the public
`mkRat` decoder and is represented by the canonical machine triple
`(sign, numerator, denominator) = (0,0,1)`. -/
theorem zero_denominator_value (n : ℕ) :
    mkRat (Equiv.intEquivNat.symm n) 0 = 0 ∧
    fractionValue 0 0 1 = 0 := by
  simp [fractionValue]

end HZInverseZigzag
end FairDivision.FE.Hardness
