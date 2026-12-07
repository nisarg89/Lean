import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftNoNeighbor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorSignUnique

/-!
# A vertical door cannot also be crossed laterally

The lifted cell's zero facet has no same-dimensional neighbor. Signed-door
uniqueness says any same-orientation facet of that cell is this zero facet.
Hence an upper vertical edge excludes a competing lateral edge in the same
direction.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A negative upper vertical door excludes a negative lateral move from
the same lifted cell. -/
theorem KuhnNestedColoring.negative_vertical_excludes_lateral {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hp : SpernerND.isPanchromatic (C.color j).color c.simplexVerts)
    (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0)
    (k : Fin ((j.val + 1) + 2))
    (hk : C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, k)⟩ < 0)
    (c' : Cell ((j.val + 1) + 1) q)
    (hn : kuhnFacetNeighbor? (kuhnFaceLiftCell c) k = some c') : False := by
  have hz := C.downward_edge_source_negative j hj c m hp hneg
  have heq : k = 0 := kuhnSignedFacet_negative_unique
    (C.color ⟨j.val + 1, hj⟩).color (kuhnFaceLiftCell c) k 0 hk hz
  subst k
  rw [kuhnFaceLiftCell_zero_neighbor_none] at hn
  cases hn

/-- A positive upper vertical door excludes a positive lateral arrival at
the same lifted cell. -/
theorem KuhnNestedColoring.positive_vertical_excludes_lateral {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (m : Fin (j.val + 2))
    (hp : SpernerND.isPanchromatic (C.color j).color c.simplexVerts)
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩)
    (k : Fin ((j.val + 1) + 2))
    (hk : 0 < C.rawSignedPort
      ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, k)⟩)
    (c' : Cell ((j.val + 1) + 1) q)
    (hn : kuhnFacetNeighbor? (kuhnFaceLiftCell c) k = some c') : False := by
  have hz := C.upward_edge_target_positive j hj c m hp hpos
  have heq : k = 0 := kuhnSignedFacet_positive_unique
    (C.color ⟨j.val + 1, hj⟩).color (kuhnFaceLiftCell c) k 0 hk hz
  subst k
  rw [kuhnFaceLiftCell_zero_neighbor_none] at hn
  cases hn

end FairDivision.FE
