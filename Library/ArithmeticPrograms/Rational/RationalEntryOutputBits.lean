import ArithmeticPrograms.Rational.RationalTableBitstream
import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Concrete output length from canonical rational arithmetic size

The FE table parser and writer use Mathlib's existing binary natural and
product encodings. This module connects their concrete file length to the
numerator/denominator size estimates proved for exact algorithm outputs.
It proves output length, not the machine time of writing the bits.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The canonical zigzag natural for an integer is at most twice its
absolute magnitude. -/
theorem intEquivNat_le_twice_natAbs (z : ℤ) :
    Equiv.intEquivNat z ≤ 2 * z.natAbs := by
  cases z with
  | ofNat k =>
      change 2 * k ≤ 2 * k
      omega
  | negSucc k =>
      change 2 * k + 1 ≤ 2 * (k + 1)
      omega

/-- Zigzag encoding adds at most two bits to absolute-magnitude encoding. -/
theorem natSize_intEquivNat_le (z : ℤ) :
    Nat.size (Equiv.intEquivNat z) ≤ Nat.size z.natAbs + 2 := by
  calc
    Nat.size (Equiv.intEquivNat z) ≤ Nat.size (2 * z.natAbs) :=
      Nat.size_le_size (intEquivNat_le_twice_natAbs z)
    _ ≤ Nat.size 2 + Nat.size z.natAbs := natSize_mul_le 2 _
    _ = Nat.size z.natAbs + 2 := by
      have htwo : Nat.size 2 = 2 := by decide
      omega

/-- The actual finite-alphabet rational code is linearly bounded by the
canonical numerator and denominator bit lengths. -/
theorem rationalEntrySymbolCost_le_arithmetic (q : ℚ) :
    rationalEntrySymbolCost q ≤
      Nat.size q.num.natAbs + Nat.size q.den + 2 := by
  have hcode : rationalEntrySymbolCost q =
      (Computability.encodeNat (Equiv.intEquivNat q.num)).length +
        (Computability.encodeNat q.den).length := by
    simp [rationalEntrySymbolCost, rationalBinaryEncoding,
      integerBinaryEncoding, Computability.encodingProd,
      Computability.encodingNatBool]
  rw [hcode, encodeNat_length, encodeNat_length]
  have h := natSize_intEquivNat_le q.num
  omega

/-- The self-delimiting Boolean entry code has a linear-size overhead. -/
theorem rationalEntryBits_length_le_arithmetic (q : ℚ) :
    (rationalEntryBits q).length ≤
      7 + 3 * (Nat.size q.num.natAbs + Nat.size q.den) := by
  rw [rationalEntryBits_length]
  have h := rationalEntrySymbolCost_le_arithmetic q
  omega

/-- The row-major table bitstream has linear length in the total canonical
numerator/denominator size, plus seven framing bits per entry. -/
theorem rationalTableBits_length_le_arithmetic {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalTableBits v).length ≤
      7 * (n * m) + 3 * rationalTableInputBits v := by
  rw [rationalTableBits_length]
  unfold tableEntryCost
  calc
    (∑ i : Fin n, ∑ g : Fin m, rationalEntryBitCost (v i g)) ≤
        ∑ i : Fin n, ∑ g : Fin m,
          (7 + 3 * (Nat.size (v i g).num.natAbs +
            Nat.size (v i g).den)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro g _
      exact rationalEntryBits_length_le_arithmetic (v i g)
    _ = 7 * (n * m) + 3 * rationalTableInputBits v := by
      simp [rationalTableInputBits, Fintype.sum_prod_type,
        Finset.sum_add_distrib, Finset.mul_sum, mul_add]
      ring

/-- The full framed rational-instance bitstream has the same linear
entry-size bound, plus the two binary-length-framed dimension fields. -/
theorem rationalInstanceBits_length_le_arithmetic {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalInstanceBits v).length ≤
      (2 * Nat.size n + 1) + (2 * Nat.size m + 1) +
        7 * (n * m) + 3 * rationalTableInputBits v := by
  rw [rationalInstanceBits_length]
  have h := rationalTableBits_length_le_arithmetic v
  rw [rationalTableBits_length] at h
  omega

end FairDivision.FE
