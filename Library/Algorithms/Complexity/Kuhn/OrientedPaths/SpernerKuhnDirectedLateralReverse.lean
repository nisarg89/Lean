import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor

/-!
# Positive-door lateral arrivals

A positive ordinary door with a geometric neighbor is entered from that
neighbor across its unique matching negative door. The neighbor operation
is reversible on the chosen facet.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A positive door with a lateral neighbor has the corresponding incoming
directed edge. -/
theorem KuhnNestedColoring.positive_lateral_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c c' : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩)
    (hn : kuhnFacetNeighbor? c m = some c') :
    KuhnNestedEdge C (some ⟨j, c'⟩) (some ⟨j, c⟩) := by
  obtain ⟨m', hf, hs⟩ :=
    C.lateral_rawSignedPort_opposite j c c' m hn
  have hneg : C.rawSignedPort ⟨j, (c', m')⟩ < 0 := by
    rw [hs]
    omega
  have hne : c' ≠ c := (kuhnFacetNeighbor?_sound c c' m hn).1
  have hrev : kuhnFacetNeighbor? c' m' = some c :=
    kuhnFacetNeighbor?_complete c' c m' m hf.symm hne.symm
  exact KuhnNestedEdge.lateral j c' c m' hneg hrev

end FairDivision.FE
