import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRelation
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedVerticalSignExact

/-!
# Endpoint signs of each directed Sperner edge

The raw sign at the entering ordinary door is positive. Across a vertical
edge, the lower rainbow cell uses the opposite edge role from its ordinary
door, while the higher zero facet retains that door's raw sign.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A negative-door lateral departure enters its neighboring cell at a
positive ordinary door. -/
theorem KuhnNestedColoring.lateral_edge_target_positive {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c' : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0)
    (hn : kuhnFacetNeighbor? c m = some c') :
    ∃ m' : Fin (j.val + 2),
      facetVerts c m = facetVerts c' m' ∧
      0 < C.rawSignedPort ⟨j, (c', m')⟩ := by
  obtain ⟨m', hf, hs⟩ :=
    C.lateral_rawSignedPort_opposite j c c' m hn
  refine ⟨m', hf, ?_⟩
  rw [hs]
  omega

/-- An upward edge from a positive-door lower rainbow cell enters its
higher lift at a positive zero-facet door. -/
theorem KuhnNestedColoring.upward_edge_target_positive {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
    (hp : SpernerND.isPanchromatic (C.color j).color c.simplexVerts)
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩) :
    0 < C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ := by
  have hd := (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp
    (by omega)
  rw [C.vertical_rawSignedPort_eq_door j hj c hp m hd]
  exact hpos

/-- A downward edge leaves the higher lift at a negative zero-facet door. -/
theorem KuhnNestedColoring.downward_edge_source_negative {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
    (hp : SpernerND.isPanchromatic (C.color j).color c.simplexVerts)
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0) :
    C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ < 0 := by
  have hd := (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp
    (by omega)
  rw [C.vertical_rawSignedPort_eq_door j hj c hp m hd]
  exact hneg

end FairDivision.FE
