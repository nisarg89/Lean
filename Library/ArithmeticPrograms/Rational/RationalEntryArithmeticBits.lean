import ArithmeticPrograms.Rational.RationalEncoding
import ArithmeticPrograms.Rational.RationalTableInputSize
import ArithmeticPrograms.Rational.RationalTableCostData
import Mathlib.Data.Num.Lemmas

/-!
# Arithmetic input length from the actual rational entry code

The explicit self-delimiting Boolean encoding contains the canonical
numerator and denominator in binary. This connects the arithmetic
`rationalTableInputBits` measure used in later coefficient bounds to the
concrete encoded input length. It does not assert a parser/runtime bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem encodePosNum_length (p : PosNum) :
    (Computability.encodePosNum p).length = p.natSize := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
  | bit1 p ih => simp [Computability.encodePosNum, PosNum.natSize, ih]

private theorem encodeNum_length (p : Num) :
    (Computability.encodeNum p).length = p.natSize := by
  cases p with
  | zero => rfl
  | pos p => exact encodePosNum_length p

/-- Mathlib's binary natural encoding writes precisely its binary digits. -/
theorem encodeNat_length (n : ℕ) :
    (Computability.encodeNat n).length = Nat.size n := by
  change (Computability.encodeNum (n : Num)).length = Nat.size n
  rw [encodeNum_length]
  simpa using (Num.natSize_to_nat (n : Num))

/-- The zigzag code of an integer is at least its absolute magnitude. -/
theorem natAbs_le_intEquivNat (z : ℤ) :
    z.natAbs ≤ Equiv.intEquivNat z := by
  cases z with
  | ofNat n =>
      change n ≤ 2 * n
      omega
  | negSucc n =>
      change n + 1 ≤ 2 * n + 1
      omega

/-- The finite-alphabet rational code contains both canonical arithmetic
fields with at least their natural binary lengths. -/
theorem rationalEntryArithmeticBits_le_symbolCost (q : ℚ) :
    Nat.size q.num.natAbs + Nat.size q.den ≤
      rationalEntrySymbolCost q := by
  have hcode : rationalEntrySymbolCost q =
      (Computability.encodeNat (Equiv.intEquivNat q.num)).length +
        (Computability.encodeNat q.den).length := by
    simp [rationalEntrySymbolCost, rationalBinaryEncoding,
      integerBinaryEncoding, Computability.encodingProd,
      Computability.encodingNatBool]
  rw [hcode, encodeNat_length, encodeNat_length]
  exact Nat.add_le_add_right
    (Nat.size_le_size (natAbs_le_intEquivNat q.num)) _

/-- The actual self-delimiting bitstream dominates the arithmetic size of
one rational input entry. -/
theorem rationalEntryArithmeticBits_le_length (q : ℚ) :
    Nat.size q.num.natAbs + Nat.size q.den ≤
      (rationalEntryBits q).length := by
  have h := rationalEntryArithmeticBits_le_symbolCost q
  rw [rationalEntryBits_length]
  omega

/-- The sum of concrete rational-entry bit lengths dominates the arithmetic
input-size measure used by the FE coefficient bounds. -/
theorem rationalTableInputBits_le_tableEntryCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v ≤ tableEntryCost rationalEntryBitCost v := by
  calc
    rationalTableInputBits v =
        ∑ i : Fin n, ∑ g : Fin m,
          (Nat.size (v i g).num.natAbs + Nat.size (v i g).den) := by
            simp [rationalTableInputBits, Fintype.sum_prod_type]
    _ ≤ ∑ i : Fin n, ∑ g : Fin m,
          rationalEntryBitCost (v i g) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro g _
            exact rationalEntryArithmeticBits_le_length (v i g)
    _ = tableEntryCost rationalEntryBitCost v := rfl

/-- The full explicit FE instance length, including its dimensions, also
dominates the arithmetic entrywise input size. -/
theorem rationalTableInputBits_le_instanceBitCost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v ≤ rationalInstanceBitCost v := by
  have h := rationalTableInputBits_le_tableEntryCost v
  unfold rationalInstanceBitCost
  omega

end FairDivision.FE
