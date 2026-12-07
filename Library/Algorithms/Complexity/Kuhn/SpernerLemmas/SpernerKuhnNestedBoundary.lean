import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDescendUnique

/-!
# Higher boundary doors in coherent nested colorings

Every boundary door above dimension one descends uniquely to a rainbow cell
on the next smaller face. This is the mathematical inverse of the upward
lift; its effective implementation is a separate bit-level obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A higher-dimensional nested boundary door has one lower rainbow cell. -/
theorem KuhnNestedColoring.boundaryDoor_descends_unique {n q d : ℕ}
    (C : KuhnNestedColoring n q)
    (hd : d + 1 < n)
    (c : Cell (d + 2) q) (m : Fin (d + 3))
    (hdoor : C.isDoor ⟨⟨d + 1, hd⟩, (c, m)⟩)
    (hnone : kuhnFacetNeighbor? c m = none) :
    ∃! lower : Cell (d + 1) q,
      c = kuhnFaceLiftCell lower ∧
      isPanchromatic (C.color ⟨d, by omega⟩).color
        lower.simplexVerts := by
  let j0 : Fin n := ⟨d, by omega⟩
  have hstep : j0.val + 1 < n := by simpa [j0] using hd
  let upper : SpernerColoring (d + 2) q := C.color ⟨d + 1, hd⟩
  have hcol : (kuhnFaceColor upper).color = (C.color j0).color := by
    funext p
    exact C.compatible j0 hstep p
  have hd' : SpernerND.isDoor upper.color (facetVerts c m) := hdoor
  obtain ⟨lower, ⟨hlift, hp⟩, _⟩ :=
    kuhnBoundaryDoor_descends_unique upper c m hd' hnone
  refine ⟨lower, ⟨hlift, ?_⟩, ?_⟩
  · simpa only [hcol] using hp
  · intro other ⟨hother, _⟩
    exact kuhnFaceLiftCell_injective (hother.symm.trans hlift)

end FairDivision.FE
