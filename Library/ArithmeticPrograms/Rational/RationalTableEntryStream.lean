import ArithmeticPrograms.Rational.RationalEntryListStream

/-!
# Row-major rational table entries as a decodable stream

The two framed dimension fields determine `n*m` entries. This file connects
the row-major bitstream to a finite list and proves that the known-length
stream parser recovers that list while preserving any following bits. The
final conversion from the list back to a dependent table is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Rational entries in the same row-major order as `rationalTableBits`. -/
def rationalTableEntries {n m : ℕ}
    (v : Fin n → Fin m → ℚ) : List ℚ :=
  (List.finRange n).flatMap fun i =>
    (List.finRange m).map fun g => v i g

/-- Exactly one list entry occurs for every agent-item pair. -/
theorem rationalTableEntries_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (rationalTableEntries v).length = n * m := by
  simp [rationalTableEntries, List.length_flatMap]

/-- The concrete table bitstream is the concatenation of its row-major
entry codes. -/
theorem rationalTableBits_eq_entriesBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    rationalTableBits v = rationalEntriesBits (rationalTableEntries v) := by
  simp [rationalTableBits, rationalEntriesBits, rationalTableEntries,
    List.flatMap_assoc, List.flatMap_map, Function.comp_def]

/-- Given the dimensions, the parser recovers all `n*m` entries and leaves
the remainder of the bitstream untouched. -/
theorem decodeRationalTableEntries_append {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (tail : List Bool) :
    decodeRationalEntries (n * m) (rationalTableBits v ++ tail) =
      some (rationalTableEntries v, tail) := by
  rw [rationalTableBits_eq_entriesBits,
    ← rationalTableEntries_length v]
  exact decodeRationalEntries_append (rationalTableEntries v) tail

end FairDivision.FE
