import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedActiveDoor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEndpointShape

/-!
# Every nontrivial directed endpoint is a top-dimensional Sperner solution

A graph-active cell has a genuine ordinary door. Thus the finite endpoint
classification applies to every cell incident to an edge, excluding isolated
zero-door states. This is a mathematical endpoint theorem; the Boolean
circuit implementation and global graph-degree bound remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A graph-active cell missing one edge direction is top-dimensional and
rainbow. -/
theorem KuhnNestedColoring.active_endpoint_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (hactive :
      (∃ s : KuhnRecursiveState n q,
        KuhnNestedEdge C s (some ⟨j, c⟩)) ∨
      (∃ t : KuhnRecursiveState n q,
        KuhnNestedEdge C (some ⟨j, c⟩) t))
    (hmissing :
      (¬ ∃ s : KuhnRecursiveState n q,
        KuhnNestedEdge C s (some ⟨j, c⟩)) ∨
      (¬ ∃ t : KuhnRecursiveState n q,
        KuhnNestedEdge C (some ⟨j, c⟩) t)) :
    j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  have hdoor : ∃ m : Fin (j.val + 2),
      C.isDoor ⟨j, (c, m)⟩ := by
    rcases hactive with ⟨s, hs⟩ | ⟨t, ht⟩
    · exact C.incoming_edge_has_door j c s hs
    · exact C.outgoing_edge_has_door j c t ht
  exact C.door_endpoint_top_rainbow hq j c hdoor hmissing

end FairDivision.FE
