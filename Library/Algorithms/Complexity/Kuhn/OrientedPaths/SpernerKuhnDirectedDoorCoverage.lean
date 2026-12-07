import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedBoundaryRoute
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedBottomBoundary
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedLateralReverse

/-!
# Every signed ordinary door has its directed edge

A negative door leaves its cell, laterally if an adjacent cell exists and
otherwise down through the lower face. The bottom boundary cannot be
negative. A positive door enters its cell, laterally if possible, otherwise
from a lower rainbow face or from the external source at dimension one.
These are mathematical graph facts; circuit implementation remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every negative ordinary door yields an outgoing directed graph edge. -/
theorem KuhnNestedColoring.negative_door_has_successor {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0) :
    ∃ s : KuhnRecursiveState n q,
      KuhnNestedEdge C (some ⟨j, c⟩) s := by
  cases hn : kuhnFacetNeighbor? c m with
  | some c' =>
      exact ⟨some ⟨j, c'⟩, KuhnNestedEdge.lateral j c c' m hneg hn⟩
  | none =>
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
          have hsome := C.negative_bottom_has_neighbor hj hq c m hneg
          simp [hn] at hsome
      | succ d =>
          obtain ⟨lower, hedge⟩ :=
            C.negative_boundary_edge (d := d) hj c m hneg hn
          exact ⟨some ⟨⟨d, by omega⟩, lower⟩, hedge⟩

/-- Every positive ordinary door yields an incoming directed graph edge. -/
theorem KuhnNestedColoring.positive_door_has_predecessor {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩) :
    ∃ s : KuhnRecursiveState n q,
      KuhnNestedEdge C s (some ⟨j, c⟩) := by
  cases hn : kuhnFacetNeighbor? c m with
  | some c' =>
      exact ⟨some ⟨j, c'⟩, C.positive_lateral_edge j c c' m hpos hn⟩
  | none =>
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
          exact ⟨none, C.positive_bottom_from_source hj hq c m hpos hn⟩
      | succ d =>
          obtain ⟨lower, hedge⟩ :=
            C.positive_boundary_edge (d := d) hj c m hpos hn
          exact ⟨some ⟨⟨d, by omega⟩, lower⟩, hedge⟩

end FairDivision.FE
