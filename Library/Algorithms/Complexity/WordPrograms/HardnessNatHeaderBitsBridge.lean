import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Num.Basic

/-!
# Mathlib binary digits used by the FE dimension header

`Computability.encodeNat` writes binary digits least-significant first.
`Nat.bits` has the same order and an arithmetic recursion by halving. This
bridge lets the eventual costed header writer use division and low-bit
operations while still producing the exact public FE bitstream.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

private theorem encodePosNum_eq_bits (p : PosNum) :
    Computability.encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one =>
      simp [Computability.encodePosNum]
  | bit0 p ih =>
      have hp : (p : ℕ) ≠ 0 :=
        ne_of_gt (PosNum.cast_pos p)
      have hcast : ((PosNum.bit0 p : PosNum) : ℕ) =
          2 * (p : ℕ) := by simp [PosNum.cast_bit0, two_mul]
      rw [Computability.encodePosNum, hcast, Nat.bit0_bits _ hp, ih]
  | bit1 p ih =>
      have hcast : ((PosNum.bit1 p : PosNum) : ℕ) =
          2 * (p : ℕ) + 1 := by simp [PosNum.cast_bit1, two_mul]
      rw [Computability.encodePosNum, hcast, Nat.bit1_bits, ih]

private theorem encodeNum_eq_bits (x : Num) :
    Computability.encodeNum x = (x : ℕ).bits := by
  cases x with
  | zero => simp [Computability.encodeNum]
  | pos p =>
      simpa [Computability.encodeNum, Num.cast_pos] using
        encodePosNum_eq_bits p

/-- Mathlib's public natural-number code is exactly the bit-list processed
by repeated halving. -/
theorem encodeNat_eq_bits (n : ℕ) :
    Computability.encodeNat n = n.bits := by
  have h := encodeNum_eq_bits (n : Num)
  simpa [Computability.encodeNat, Num.to_of_nat n] using h

/-- The FE dimension field is a unary bit-length prefix followed by
least-significant-first binary digits. -/
theorem lengthPrefixedNatBits_eq_bits (n : ℕ) :
    FairDivision.FE.lengthPrefixedNatBits n =
      List.replicate n.size true ++ [false] ++ n.bits := by
  simp [FairDivision.FE.lengthPrefixedNatBits, encodeNat_eq_bits]

end FairDivision.FE.Hardness
