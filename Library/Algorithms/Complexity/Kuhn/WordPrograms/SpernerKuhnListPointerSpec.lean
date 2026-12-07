import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnWordPointerSpec
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedListMap

/-!
# Boolean-list specification of nested Kuhn predecessor and successor

The optional uniform pointer-to-circuit compiler consumes functions on
`List Bool`. These semantic functions lift the compiled finite directed graph
through the exact-width list codec. They are not yet FP machines.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Semantic successor on all Boolean lists. -/
noncomputable def KuhnNestedColoring.successorListSpec {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool) : List Bool :=
  liftKuhnRecursiveStateListMap C.successorState? l

/-- Semantic predecessor on all Boolean lists. -/
noncomputable def KuhnNestedColoring.predecessorListSpec {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool) : List Bool :=
  liftKuhnRecursiveStateListMap C.predecessorState? l

/-- Every list keeps its original width under the semantic successor. -/
theorem KuhnNestedColoring.successorListSpec_length {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool) :
    (C.successorListSpec l).length = l.length :=
  liftKuhnRecursiveStateListMap_length C.successorState? l

/-- Every list keeps its original width under the semantic predecessor. -/
theorem KuhnNestedColoring.predecessorListSpec_length {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool) :
    (C.predecessorListSpec l).length = l.length :=
  liftKuhnRecursiveStateListMap_length C.predecessorState? l

/-- On every exact-width word, the Boolean-list successor is precisely
the serialization of the fixed-width successor specification. -/
theorem KuhnNestedColoring.successorListSpec_toList {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q)) :
    C.successorListSpec (eolWordToList w) =
      eolWordToList (C.successorWordSpec w) := by
  simp [KuhnNestedColoring.successorListSpec,
    KuhnNestedColoring.successorWordSpec,
    liftKuhnRecursiveStateListMap, eolWordOfList?_toList]

/-- On every exact-width word, the Boolean-list predecessor is precisely
the serialization of the fixed-width predecessor specification. -/
theorem KuhnNestedColoring.predecessorListSpec_toList {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q)) :
    C.predecessorListSpec (eolWordToList w) =
      eolWordToList (C.predecessorWordSpec w) := by
  simp [KuhnNestedColoring.predecessorListSpec,
    KuhnNestedColoring.predecessorWordSpec,
    liftKuhnRecursiveStateListMap, eolWordOfList?_toList]

/-- The semantic successor sends the exact source list of a graph edge to
the exact target list. -/
theorem KuhnNestedColoring.successorListSpec_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    C.successorListSpec (kuhnRecursiveStateToList s) =
      kuhnRecursiveStateToList t := by
  unfold KuhnNestedColoring.successorListSpec
  exact liftKuhnRecursiveStateListMap_success C.successorState?
    s t (C.successorState?_eq_of_edge s t h)

/-- The semantic predecessor sends the exact target list of a graph edge
to the exact source list. -/
theorem KuhnNestedColoring.predecessorListSpec_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    C.predecessorListSpec (kuhnRecursiveStateToList t) =
      kuhnRecursiveStateToList s := by
  unfold KuhnNestedColoring.predecessorListSpec
  exact liftKuhnRecursiveStateListMap_success C.predecessorState?
    t s (C.predecessorState?_eq_of_edge s t h)

/-- The external source has a predecessor self-loop as a Boolean list. -/
theorem KuhnNestedColoring.predecessorListSpec_source {n q : ℕ}
    (C : KuhnNestedColoring n q) :
    C.predecessorListSpec
        (kuhnRecursiveStateToList (none : KuhnRecursiveState n q)) =
      kuhnRecursiveStateToList (none : KuhnRecursiveState n q) := by
  unfold KuhnNestedColoring.predecessorListSpec
  exact liftKuhnRecursiveStateListMap_failed C.predecessorState?
    none C.source_predecessorState?_none

/-- At positive dimension and scale, the external source points to the
prescribed first cell as a Boolean list. -/
theorem KuhnNestedColoring.successorListSpec_source {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    C.successorListSpec
        (kuhnRecursiveStateToList (none : KuhnRecursiveState n q)) =
      kuhnRecursiveStateToList
        (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩) := by
  unfold KuhnNestedColoring.successorListSpec
  exact liftKuhnRecursiveStateListMap_success C.successorState?
    none (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)
    (C.source_successorState?_canonical hn hq)

/-- Parsing a list as a fixed word and serializing it again recovers the
original list whenever parsing succeeds. -/
private theorem eolWordToList_ofList?_some (bits : ℕ) (l : List Bool)
    (w : EOLWord bits) (h : eolWordOfList? bits l = some w) :
    eolWordToList w = l := by
  unfold eolWordOfList? at h
  split_ifs at h with hlen
  · cases Option.some.inj h
    exact eolWordToList_ofList l hlen

/-- A correct-width but noncanonical list is also isolated by the semantic
successor. -/
theorem KuhnNestedColoring.successorListSpec_rejected {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool)
    (h : kuhnRecursiveStateFromList? n q l = none) :
    C.successorListSpec l = l := by
  unfold KuhnNestedColoring.successorListSpec liftKuhnRecursiveStateListMap
  cases hp : eolWordOfList? (kuhnNestedWordBits n q) l with
  | none => simp
  | some w =>
      have hw : kuhnRecursiveStateFromWord? w = none := by
        simpa [kuhnRecursiveStateFromList?, hp] using h
      simp only [liftKuhnRecursiveStateMap_rejected C.successorState? w hw]
      exact eolWordToList_ofList?_some _ l w hp

/-- A correct-width but noncanonical list is isolated by the semantic
predecessor. -/
theorem KuhnNestedColoring.predecessorListSpec_rejected {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool)
    (h : kuhnRecursiveStateFromList? n q l = none) :
    C.predecessorListSpec l = l := by
  unfold KuhnNestedColoring.predecessorListSpec liftKuhnRecursiveStateListMap
  cases hp : eolWordOfList? (kuhnNestedWordBits n q) l with
  | none => simp
  | some w =>
      have hw : kuhnRecursiveStateFromWord? w = none := by
        simpa [kuhnRecursiveStateFromList?, hp] using h
      simp only [liftKuhnRecursiveStateMap_rejected C.predecessorState? w hw]
      exact eolWordToList_ofList?_some _ l w hp

/-- A wrong-width list is isolated under the successor. -/
theorem KuhnNestedColoring.successorListSpec_wrong_length {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool)
    (h : l.length ≠ kuhnNestedWordBits n q) :
    C.successorListSpec l = l :=
  liftKuhnRecursiveStateListMap_wrong_length C.successorState? l h

/-- A wrong-width list is isolated under the predecessor. -/
theorem KuhnNestedColoring.predecessorListSpec_wrong_length {n q : ℕ}
    (C : KuhnNestedColoring n q) (l : List Bool)
    (h : l.length ≠ kuhnNestedWordBits n q) :
    C.predecessorListSpec l = l :=
  liftKuhnRecursiveStateListMap_wrong_length C.predecessorState? l h

end FairDivision.FE
