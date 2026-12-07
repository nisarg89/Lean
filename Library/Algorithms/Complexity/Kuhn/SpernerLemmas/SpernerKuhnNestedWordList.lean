import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordDecode
import Algorithms.Complexity.EndOfLine.Words.EndOfLineWordList

/-!
# Exact list codec for nested Kuhn graph states

The FE finite-word representation is serialized as a Boolean list for the
optional GameTheory pointer compiler. Wrong lengths are rejected before
interpreting the state word. This bridge establishes correctness of the
representation, not a uniform `Complexity.FP` runtime bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Serialize a nested graph state as a fixed-length Boolean list. -/
def kuhnRecursiveStateToList {n q : ℕ}
    (s : KuhnRecursiveState n q) : List Bool :=
  eolWordToList (kuhnRecursiveStateWord s)

/-- Parse only exact-length Boolean lists as canonical nested graph states. -/
def kuhnRecursiveStateFromList? (n q : ℕ) (l : List Bool) :
    Option (KuhnRecursiveState n q) :=
  (eolWordOfList? (kuhnNestedWordBits n q) l).bind
    kuhnRecursiveStateFromWord?

@[simp] theorem kuhnRecursiveStateToList_length {n q : ℕ}
    (s : KuhnRecursiveState n q) :
    (kuhnRecursiveStateToList s).length = kuhnNestedWordBits n q := by
  exact eolWordToList_length _

/-- Every canonical state survives list serialization and parsing. -/
theorem kuhnRecursiveStateFromList?_encode {n q : ℕ}
    (s : KuhnRecursiveState n q) :
    kuhnRecursiveStateFromList? n q (kuhnRecursiveStateToList s) = some s := by
  simp [kuhnRecursiveStateFromList?, kuhnRecursiveStateToList,
    eolWordOfList?_toList, kuhnRecursiveStateFromWord?_encode]

/-- A list with the wrong width is rejected, including at zero dimension. -/
theorem kuhnRecursiveStateFromList?_wrong_length (n q : ℕ)
    (l : List Bool) (h : l.length ≠ kuhnNestedWordBits n q) :
    kuhnRecursiveStateFromList? n q l = none := by
  simp [kuhnRecursiveStateFromList?, eolWordOfList?, h]

end FairDivision.FE
