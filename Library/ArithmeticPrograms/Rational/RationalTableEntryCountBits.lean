import ArithmeticPrograms.Rational.RationalTableEntryStream
import ArithmeticPrograms.Rational.RationalEntryOutputBits

/-! The unchanged generic table-entry bit-count proof, separated from the
Kuhn point-query size specializations. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridDirectStreamWordBound

private theorem entries_count_le_bits (entries : List ℚ) :
    entries.length ≤ (rationalEntriesBits entries).length := by
  induction entries with
  | nil => simp [rationalEntriesBits]
  | cons q rest ih =>
      change rest.length ≤ (rest.flatMap rationalEntryBits).length at ih
      have hentry := rationalEntryBits_length q
      simp only [rationalEntriesBits, List.flatMap_cons,
        List.length_append, List.length_cons]
      omega

/-- A row-major table includes at least one terminator per valuation. -/
theorem table_count_le_bits
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    n * m ≤ (rationalTableBits v).length := by
  rw [rationalTableBits_eq_entriesBits]
  rw [← rationalTableEntries_length v]
  exact entries_count_le_bits (rationalTableEntries v)

end FairDivision.FE.SpernerRawGridDirectStreamWordBound
