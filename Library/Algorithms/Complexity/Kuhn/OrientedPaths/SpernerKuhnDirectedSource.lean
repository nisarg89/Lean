import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRelation

/-!
# Canonical source of the recursive Sperner graph

The external state has no entering edge and exactly its prescribed
one-dimensional outgoing cell whenever the grid and dimension are positive.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- No directed Sperner edge enters the external source state. -/
theorem KuhnNestedEdge.no_edge_into_source {n q : ℕ}
    (C : KuhnNestedColoring n q) (s : KuhnRecursiveState n q) :
    ¬ KuhnNestedEdge C s none := by
  intro h
  cases h

/-- Every edge leaving the external source reaches the canonical cell. -/
theorem KuhnNestedEdge.source_target_unique {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (s : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C none s) :
    s = some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ := by
  cases h
  rfl

/-- The canonical source edge exists for positive dimension and grid size. -/
theorem KuhnNestedEdge.source_exists {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q) :
    KuhnNestedEdge C none
      (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩) :=
  KuhnNestedEdge.source hn hq

end FairDivision.FE
