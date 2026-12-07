import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropLift
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDoor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftDoor

/-!
# Every higher boundary door descends to a rainbow lower cell

This staged theorem targets the mathematical face-incidence gap for
recursive boundary routing. Directed graph wiring and succinct circuits
remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A properly colored higher door with no same-dimensional neighbor is
precisely the zero facet of a lifted, fully labeled lower Kuhn cell. -/
theorem kuhnBoundaryDoor_descends {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 2) q) (m : Fin (d + 3))
    (hdoor : isDoor C.color (facetVerts c m))
    (hnone : kuhnFacetNeighbor? c m = none) :
    ∃ lower : Cell (d + 1) q,
      c = kuhnFaceLiftCell lower ∧
        isPanchromatic (kuhnFaceColor C).color lower.simplexVerts := by
  obtain ⟨rfl, hface⟩ :=
    kuhnDoor_no_neighbor_zero_facet C c m hdoor hnone
  let lower := kuhnFaceDropCell c hface
  have hlift : kuhnFaceLiftCell lower = c :=
    kuhnFaceDropCell_lift_eq c hface
  refine ⟨lower, hlift.symm, ?_⟩
  rw [← hlift] at hdoor
  exact (kuhnFaceLift_zero_door_iff_panchromatic C lower).1 hdoor

end FairDivision.FE
