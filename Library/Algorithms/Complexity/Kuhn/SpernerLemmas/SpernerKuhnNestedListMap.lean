import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordList
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordMap

/-!
# Length-preserving Boolean-list lift of a nested-state transition

This is the `List Bool` shape expected by the optional external pointer
compiler. It totalizes a partial nested-state transition, preserving the
input length and self-looping on wrong-length lists. These are mathematical
and representation properties; they do not establish `Complexity.FP`.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Lift a partial nested-state map to all Boolean lists. -/
def liftKuhnRecursiveStateListMap {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (l : List Bool) : List Bool :=
  match eolWordOfList? (kuhnNestedWordBits n q) l with
  | none => l
  | some w => eolWordToList (liftKuhnRecursiveStateMap step w)

/-- Every Boolean list retains its length under the lifted map. -/
theorem liftKuhnRecursiveStateListMap_length {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (l : List Bool) :
    (liftKuhnRecursiveStateListMap step l).length = l.length := by
  by_cases h : l.length = kuhnNestedWordBits n q
  · simp [liftKuhnRecursiveStateListMap, eolWordOfList?, h,
      eolWordToList_length]
  · simp [liftKuhnRecursiveStateListMap, eolWordOfList?, h]

/-- Wrong-length lists are fixed points. -/
theorem liftKuhnRecursiveStateListMap_wrong_length {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (l : List Bool) (h : l.length ≠ kuhnNestedWordBits n q) :
    liftKuhnRecursiveStateListMap step l = l := by
  simp [liftKuhnRecursiveStateListMap, eolWordOfList?, h]

/-- A successful transition on a canonical state list returns the canonical
list of its target. -/
theorem liftKuhnRecursiveStateListMap_success {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (s t : KuhnRecursiveState n q) (h : step s = some t) :
    liftKuhnRecursiveStateListMap step (kuhnRecursiveStateToList s) =
      kuhnRecursiveStateToList t := by
  simp [liftKuhnRecursiveStateListMap, kuhnRecursiveStateToList,
    eolWordOfList?_toList, liftKuhnRecursiveStateMap,
    kuhnRecursiveStateFromWord?_encode, h]

/-- A failed transition self-loops on a canonical state list. -/
theorem liftKuhnRecursiveStateListMap_failed {n q : ℕ}
    (step : KuhnRecursiveState n q → Option (KuhnRecursiveState n q))
    (s : KuhnRecursiveState n q) (h : step s = none) :
    liftKuhnRecursiveStateListMap step (kuhnRecursiveStateToList s) =
      kuhnRecursiveStateToList s := by
  simp [liftKuhnRecursiveStateListMap, kuhnRecursiveStateToList,
    eolWordOfList?_toList, liftKuhnRecursiveStateMap,
    kuhnRecursiveStateFromWord?_encode, h]

end FairDivision.FE
