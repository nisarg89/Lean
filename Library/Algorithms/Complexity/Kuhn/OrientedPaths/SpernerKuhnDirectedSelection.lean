import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSource

/-!
# Mathematical selectors for directed recursive Kuhn edges

These selectors package the finite directed relation as total partial pointers.
They use classical choice and make no computational-complexity claim. Once
incoming and outgoing uniqueness are proved, they identify the unique graph
neighbor. Binary serialization and uniform `FP` proofs remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Select an outgoing directed neighbor, if one exists. This is a
mathematical specification, not an executable polynomial-time pointer. -/
noncomputable def KuhnNestedColoring.successorState? {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    Option (KuhnRecursiveState n q) := by
  classical
  exact if h : ∃ t, KuhnNestedEdge C s t then some (Classical.choose h) else none

/-- Select an incoming directed neighbor, if one exists. -/
noncomputable def KuhnNestedColoring.predecessorState? {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    Option (KuhnRecursiveState n q) := by
  classical
  exact if h : ∃ t, KuhnNestedEdge C t s then some (Classical.choose h) else none

/-- A selected successor is a genuine directed edge. -/
theorem KuhnNestedColoring.successorState?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (h : C.successorState? s = some t) : KuhnNestedEdge C s t := by
  classical
  unfold KuhnNestedColoring.successorState? at h
  split_ifs at h with hex
  have heq : Classical.choose hex = t := Option.some.inj h
  simpa only [heq] using (Classical.choose_spec hex)

/-- A selected predecessor is a genuine directed edge. -/
theorem KuhnNestedColoring.predecessorState?_sound {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (h : C.predecessorState? s = some t) : KuhnNestedEdge C t s := by
  classical
  unfold KuhnNestedColoring.predecessorState? at h
  split_ifs at h with hex
  have heq : Classical.choose hex = t := Option.some.inj h
  simpa only [heq] using (Classical.choose_spec hex)

/-- The successor selector is empty exactly when no outgoing edge exists. -/
theorem KuhnNestedColoring.successorState?_eq_none_iff {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    C.successorState? s = none ↔ ¬ ∃ t, KuhnNestedEdge C s t := by
  classical
  unfold KuhnNestedColoring.successorState?
  by_cases h : ∃ t, KuhnNestedEdge C s t <;> simp [h]

/-- The predecessor selector is empty exactly when no incoming edge exists. -/
theorem KuhnNestedColoring.predecessorState?_eq_none_iff {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    C.predecessorState? s = none ↔ ¬ ∃ t, KuhnNestedEdge C t s := by
  classical
  unfold KuhnNestedColoring.predecessorState?
  by_cases h : ∃ t, KuhnNestedEdge C t s <;> simp [h]

/-- Under outgoing uniqueness, selection recovers the specified neighbor. -/
theorem KuhnNestedColoring.successorState?_eq_of_unique {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (hedge : KuhnNestedEdge C s t)
    (hunique : ∀ u, KuhnNestedEdge C s u → u = t) :
    C.successorState? s = some t := by
  classical
  unfold KuhnNestedColoring.successorState?
  split_ifs with hex
  · exact congrArg some (hunique _ (Classical.choose_spec hex))
  · exact (hex ⟨t, hedge⟩).elim

/-- Under incoming uniqueness, selection recovers the specified neighbor. -/
theorem KuhnNestedColoring.predecessorState?_eq_of_unique {n q : ℕ}
    (C : KuhnNestedColoring n q) (s t : KuhnRecursiveState n q)
    (hedge : KuhnNestedEdge C t s)
    (hunique : ∀ u, KuhnNestedEdge C u s → u = t) :
    C.predecessorState? s = some t := by
  classical
  unfold KuhnNestedColoring.predecessorState?
  split_ifs with hex
  · exact congrArg some (hunique _ (Classical.choose_spec hex))
  · exact (hex ⟨t, hedge⟩).elim

/-- The external source has no mathematical predecessor. -/
theorem KuhnNestedColoring.source_predecessorState?_none {n q : ℕ}
    (C : KuhnNestedColoring n q) :
    C.predecessorState? none = none := by
  apply (C.predecessorState?_eq_none_iff none).2
  rintro ⟨s, hs⟩
  exact (KuhnNestedEdge.no_edge_into_source C s) hs

/-- For positive dimension and grid scale, the external source has exactly
its prescribed canonical one-dimensional successor. -/
theorem KuhnNestedColoring.source_successorState?_canonical {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    C.successorState? none =
      some (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩) := by
  apply C.successorState?_eq_of_unique none
    (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)
  · exact KuhnNestedEdge.source_exists C hn hq
  · intro s hs
    exact KuhnNestedEdge.source_target_unique C hn hq s hs

end FairDivision.FE
