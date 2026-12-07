import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWord
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidityCorrect

/-!
# Computable decoding of a flat nested Kuhn-state word

The parser checks the source flag, binary face tag, cell payload, and exact
canonical re-encoding. The last check rejects nonzero padding and every
other alias. Its local correctness is independent of any FP runtime proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Decode a nested source or cell word, rejecting malformed encodings. -/
def kuhnRecursiveStateFromWord? {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) :
    Option (KuhnRecursiveState n q) :=
  if kuhnNestedWordSourceFlag w then
    if w = kuhnNestedSourceWord n q then some none else none
  else
    match kuhnNestedDimensionFromBits? (kuhnNestedWordDimension w) with
    | none => none
    | some j =>
        match kuhnCellFromWord?
            (eolWordTrim (kuhnCellWordBits_le_nested (q := q) j)
              (kuhnNestedWordPayload w)) with
        | none => none
        | some c =>
            if w = kuhnNestedCellWord j c then some (some ⟨j, c⟩) else none

/-- The canonical external-source word decodes to the external source. -/
theorem kuhnRecursiveStateFromWord?_source (n q : ℕ) :
    kuhnRecursiveStateFromWord? (kuhnNestedSourceWord n q) = some none := by
  simp [kuhnRecursiveStateFromWord?, kuhnNestedSourceFlag_true]

/-- A canonical cell word decodes to exactly its face and cell. -/
theorem kuhnRecursiveStateFromWord?_cell {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    kuhnRecursiveStateFromWord? (kuhnNestedCellWord j c) =
      some (some ⟨j, c⟩) := by
  simp [kuhnRecursiveStateFromWord?, kuhnNestedCellFlag_false,
    kuhnNestedWordDimension_cell, kuhnNestedDimensionFromBits?_encode,
    kuhnNestedWordPayload_cell, kuhnNestedCellPayload_trim,
    kuhnCellFromWord?_cell]

/-- The complete mathematical graph-state encoding round-trips through the
computable parser. -/
theorem kuhnRecursiveStateFromWord?_encode {n q : ℕ}
    (s : KuhnRecursiveState n q) :
    kuhnRecursiveStateFromWord? (kuhnRecursiveStateWord s) = some s := by
  cases s with
  | none => exact kuhnRecursiveStateFromWord?_source n q
  | some s =>
      obtain ⟨j, c⟩ := s
      exact kuhnRecursiveStateFromWord?_cell j c

end FairDivision.FE
