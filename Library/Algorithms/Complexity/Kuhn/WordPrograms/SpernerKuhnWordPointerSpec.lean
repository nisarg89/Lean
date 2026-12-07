import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEOL
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordMap

/-!
# Fixed-width word specification of the nested Kuhn graph

These word maps lift the exact mathematical predecessor and successor
selectors. They are noncomputable specifications because those selectors use
classical choice. Future uniform FP machines must be proved extensionally
equal to these maps on canonical words and must isolate rejected words.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Mathematical successor word map, with rejected words isolated. -/
noncomputable def KuhnNestedColoring.successorWordSpec {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q)) :
    EOLWord (kuhnNestedWordBits n q) :=
  liftKuhnRecursiveStateMap C.successorState? w

/-- Mathematical predecessor word map, with rejected words isolated. -/
noncomputable def KuhnNestedColoring.predecessorWordSpec {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q)) :
    EOLWord (kuhnNestedWordBits n q) :=
  liftKuhnRecursiveStateMap C.predecessorState? w

/-- A missing outgoing edge is represented by a word self-loop. -/
theorem KuhnNestedColoring.successorWordSpec_state_none {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q)
    (h : C.successorState? s = none) :
    C.successorWordSpec (kuhnRecursiveStateWord s) =
      kuhnRecursiveStateWord s := by
  unfold KuhnNestedColoring.successorWordSpec
  exact liftKuhnRecursiveStateMap_failed C.successorState?
    (kuhnRecursiveStateWord s) s
    (kuhnRecursiveStateFromWord?_encode s) h

/-- A chosen outgoing edge is represented by its target word. -/
theorem KuhnNestedColoring.successorWordSpec_state_some {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (h : C.successorState? s = some t) :
    C.successorWordSpec (kuhnRecursiveStateWord s) =
      kuhnRecursiveStateWord t := by
  unfold KuhnNestedColoring.successorWordSpec
  exact liftKuhnRecursiveStateMap_success C.successorState?
    (kuhnRecursiveStateWord s) s t
    (kuhnRecursiveStateFromWord?_encode s) h

/-- A missing incoming edge is represented by a word self-loop. -/
theorem KuhnNestedColoring.predecessorWordSpec_state_none {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q)
    (h : C.predecessorState? s = none) :
    C.predecessorWordSpec (kuhnRecursiveStateWord s) =
      kuhnRecursiveStateWord s := by
  unfold KuhnNestedColoring.predecessorWordSpec
  exact liftKuhnRecursiveStateMap_failed C.predecessorState?
    (kuhnRecursiveStateWord s) s
    (kuhnRecursiveStateFromWord?_encode s) h

/-- A chosen incoming edge is represented by its source word. -/
theorem KuhnNestedColoring.predecessorWordSpec_state_some {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (h : C.predecessorState? s = some t) :
    C.predecessorWordSpec (kuhnRecursiveStateWord s) =
      kuhnRecursiveStateWord t := by
  unfold KuhnNestedColoring.predecessorWordSpec
  exact liftKuhnRecursiveStateMap_success C.predecessorState?
    (kuhnRecursiveStateWord s) s t
    (kuhnRecursiveStateFromWord?_encode s) h

/-- A graph edge is exactly the successor of its canonical source word. -/
theorem KuhnNestedColoring.successorWordSpec_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    C.successorWordSpec (kuhnRecursiveStateWord s) =
      kuhnRecursiveStateWord t := by
  unfold KuhnNestedColoring.successorWordSpec
  exact liftKuhnRecursiveStateMap_success C.successorState?
    (kuhnRecursiveStateWord s) s t
    (kuhnRecursiveStateFromWord?_encode s)
    (C.successorState?_eq_of_edge s t h)

/-- A graph edge is exactly the predecessor of its canonical target word. -/
theorem KuhnNestedColoring.predecessorWordSpec_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    C.predecessorWordSpec (kuhnRecursiveStateWord t) =
      kuhnRecursiveStateWord s := by
  unfold KuhnNestedColoring.predecessorWordSpec
  exact liftKuhnRecursiveStateMap_success C.predecessorState?
    (kuhnRecursiveStateWord t) t s
    (kuhnRecursiveStateFromWord?_encode t)
    (C.predecessorState?_eq_of_edge s t h)

/-- The canonical external source has a predecessor self-loop. -/
theorem KuhnNestedColoring.predecessorWordSpec_source {n q : ℕ}
    (C : KuhnNestedColoring n q) :
    C.predecessorWordSpec
        (kuhnRecursiveStateWord (none : KuhnRecursiveState n q)) =
      kuhnRecursiveStateWord none := by
  unfold KuhnNestedColoring.predecessorWordSpec
  exact liftKuhnRecursiveStateMap_failed C.predecessorState?
    (kuhnRecursiveStateWord (none : KuhnRecursiveState n q)) none
    (kuhnRecursiveStateFromWord?_encode none)
    C.source_predecessorState?_none

/-- At positive dimension and scale, the canonical external source points
to the prescribed one-dimensional cell word. -/
theorem KuhnNestedColoring.successorWordSpec_source {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    C.successorWordSpec
        (kuhnRecursiveStateWord (none : KuhnRecursiveState n q)) =
      kuhnRecursiveStateWord
        (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩) := by
  unfold KuhnNestedColoring.successorWordSpec
  exact liftKuhnRecursiveStateMap_success C.successorState?
    (kuhnRecursiveStateWord (none : KuhnRecursiveState n q)) none
    (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)
    (kuhnRecursiveStateFromWord?_encode none)
    (C.source_successorState?_canonical hn hq)

/-- A malformed or noncanonical fixed word is a successor self-loop. -/
theorem KuhnNestedColoring.successorWordSpec_rejected {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q))
    (h : kuhnRecursiveStateFromWord? w = none) :
    C.successorWordSpec w = w :=
  liftKuhnRecursiveStateMap_rejected C.successorState? w h

/-- A malformed or noncanonical fixed word is a predecessor self-loop. -/
theorem KuhnNestedColoring.predecessorWordSpec_rejected {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (w : EOLWord (kuhnNestedWordBits n q))
    (h : kuhnRecursiveStateFromWord? w = none) :
    C.predecessorWordSpec w = w :=
  liftKuhnRecursiveStateMap_rejected C.predecessorState? w h

end FairDivision.FE
