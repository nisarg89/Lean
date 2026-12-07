import Algorithms.Complexity.EndOfLine.Words.EndOfLineFiniteCircuit
import Mathlib.Data.List.OfFn

/-!
# Fixed Boolean words as length-indexed lists

The local finite EOL development uses `Fin bits → Bool`; the optional
GameTheory pointer compiler takes `List Bool`. This exact round trip is the
representation bridge. It makes no polynomial-runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Serialize a fixed Boolean word as a list. -/
def eolWordToList {bits : ℕ} (w : EOLWord bits) : List Bool := List.ofFn w

@[simp] theorem eolWordToList_length {bits : ℕ} (w : EOLWord bits) :
    (eolWordToList w).length = bits := by
  simp [eolWordToList]

/-- Read a list with a proven exact length as a fixed Boolean word. -/
def eolWordOfList {bits : ℕ} (l : List Bool) (h : l.length = bits) :
    EOLWord bits :=
  fun i => l.get (Fin.cast h.symm i)

/-- A fixed word is recovered after list serialization and parsing. -/
theorem eolWordOfList_toList {bits : ℕ} (w : EOLWord bits) :
    eolWordOfList (eolWordToList w) (eolWordToList_length w) = w := by
  funext i
  simp only [eolWordOfList, eolWordToList, List.get_ofFn]
  apply congrArg w
  apply Fin.ext
  rfl

/-- An exact-length list is recovered after parsing and serialization. -/
theorem eolWordToList_ofList {bits : ℕ} (l : List Bool)
    (h : l.length = bits) :
    eolWordToList (eolWordOfList l h) = l := by
  cases h
  change List.ofFn l.get = l
  exact List.ofFn_get l

/-- Reject lists of the wrong length before interpreting them as words. -/
def eolWordOfList? (bits : ℕ) (l : List Bool) : Option (EOLWord bits) :=
  if h : l.length = bits then some (eolWordOfList l h) else none

/-- The total parser accepts every serialized local fixed word. -/
theorem eolWordOfList?_toList {bits : ℕ} (w : EOLWord bits) :
    eolWordOfList? bits (eolWordToList w) = some w := by
  unfold eolWordOfList?
  simp [eolWordToList_length, eolWordOfList_toList]

end FairDivision.FE
