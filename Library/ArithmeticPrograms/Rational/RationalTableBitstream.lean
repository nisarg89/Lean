import ArithmeticPrograms.Rational.RationalEntryArithmeticBits

/-!
# A concrete framed bitstream for rational valuation tables

The two dimensions are written with unary binary-length prefixes. The table
then writes each already self-delimiting rational entry in row-major order.
This gives a concrete bitstream whose length is linearly comparable to the
`rationalInstanceBitCost` measure used in the FE size bounds. Parsing the
whole dependent instance and machine time for writing it are separate steps.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem finRange_flatMap_length {n : ℕ} {α : Type*}
    (f : Fin n → List α) :
    ((List.finRange n).flatMap f).length =
      ∑ i : Fin n, (f i).length := by
  rw [List.length_flatMap]
  rw [← List.sum_toFinset (fun i : Fin n => (f i).length)
    (List.nodup_finRange n)]
  simp

/-- A natural number with a unary prefix for the length of its binary code. -/
def lengthPrefixedNatBits (k : ℕ) : List Bool :=
  List.replicate (Nat.size k) true ++ [false] ++ Computability.encodeNat k

/-- Exact bit length of the self-delimiting dimension field. -/
theorem lengthPrefixedNatBits_length (k : ℕ) :
    (lengthPrefixedNatBits k).length = 2 * Nat.size k + 1 := by
  simp [lengthPrefixedNatBits, encodeNat_length]
  omega

/-- Row-major bitstream of the individually framed rational entries. -/
def rationalTableBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List Bool :=
  (List.finRange n).flatMap fun i =>
    (List.finRange m).flatMap fun g => rationalEntryBits (v i g)

/-- Exact length of the concrete row-major rational table bitstream. -/
theorem rationalTableBits_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalTableBits v).length =
      tableEntryCost rationalEntryBitCost v := by
  unfold rationalTableBits tableEntryCost
  rw [finRange_flatMap_length]
  apply Finset.sum_congr rfl
  intro i _
  rw [finRange_flatMap_length]
  rfl

/-- The binary data file consists of framed dimensions followed by the
framed row-major valuation entries. -/
def rationalInstanceBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List Bool :=
  lengthPrefixedNatBits n ++ lengthPrefixedNatBits m ++ rationalTableBits v

/-- Exact bit length of the concrete data file. -/
theorem rationalInstanceBits_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalInstanceBits v).length =
      (2 * Nat.size n + 1) + (2 * Nat.size m + 1) +
        tableEntryCost rationalEntryBitCost v := by
  simp [rationalInstanceBits, lengthPrefixedNatBits_length,
    rationalTableBits_length, add_assoc]

/-- The abstract size measure is bounded by the concrete data file length. -/
theorem rationalInstanceBitCost_le_bits_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalInstanceBitCost v ≤ (rationalInstanceBits v).length := by
  rw [rationalInstanceBits_length]
  unfold rationalInstanceBitCost
  omega

/-- Conversely the concrete data file has at most twice the abstract size,
plus two framing bits. -/
theorem rationalInstanceBits_length_le_twice_cost {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalInstanceBits v).length ≤
      2 * rationalInstanceBitCost v + 2 := by
  rw [rationalInstanceBits_length]
  unfold rationalInstanceBitCost
  omega

/-- The arithmetic table-size measure is bounded by the actual framed
valuation-file length. -/
theorem rationalTableInputBits_le_instanceBits_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableInputBits v ≤ (rationalInstanceBits v).length :=
  (rationalTableInputBits_le_instanceBitCost v).trans
    (rationalInstanceBitCost_le_bits_length v)

/-- A positive agent count lets the table's entry count dominate the
item count, and the ordinary bitstream dominates the entry count. -/
theorem itemCount_le_rationalInstanceBits_length
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) :
    m ≤ (rationalInstanceBits v).length := by
  have hmn : m ≤ n * m := by
    calc
      m = 1 * m := by simp
      _ ≤ n * m := Nat.mul_le_mul_right m (by omega : 1 ≤ n)
  have hentries := tableEntryCost_card_le v
  have hCost :
      tableEntryCost rationalEntryBitCost v ≤
        rationalInstanceBitCost v := by
    simp [rationalInstanceBitCost]
  exact (hmn.trans hentries).trans
    (hCost.trans (rationalInstanceBitCost_le_bits_length v))


end FairDivision.FE
