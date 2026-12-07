import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDescend

/-!
# Unique lower cell for every higher boundary door

The canonical face lift preserves the full ordered vertex chain. Since the
face point embedding is injective, the lift is injective on cells. This
upgrades the compiled boundary-door descent to unique existence.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Two lower Kuhn cells with the same higher face lift coincide. -/
theorem kuhnFaceLiftCell_injective {d q : ℕ} :
    Function.Injective (kuhnFaceLiftCell (d := d) (q := q)) := by
  intro a b h
  apply Cell.ext_of_vertex_eq
  intro k
  apply kuhnFaceEmbed_injective
  calc
    kuhnFaceEmbed (a.vertex k) =
        (kuhnFaceLiftCell a).vertex k.succ :=
          (kuhnFaceLiftCell_vertex_succ a k).symm
    _ = (kuhnFaceLiftCell b).vertex k.succ :=
          congrArg (fun z : Cell (d + 2) q => z.vertex k.succ) h
    _ = kuhnFaceEmbed (b.vertex k) :=
          kuhnFaceLiftCell_vertex_succ b k

/-- Every properly colored higher boundary door with no lateral neighbor
is the lift of exactly one rainbow lower cell. -/
theorem kuhnBoundaryDoor_descends_unique {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 2) q) (m : Fin (d + 3))
    (hdoor : isDoor C.color (facetVerts c m))
    (hnone : kuhnFacetNeighbor? c m = none) :
    ∃! lower : Cell (d + 1) q,
      c = kuhnFaceLiftCell lower ∧
        isPanchromatic (kuhnFaceColor C).color lower.simplexVerts := by
  obtain ⟨lower, hlift, hp⟩ :=
    kuhnBoundaryDoor_descends C c m hdoor hnone
  refine ⟨lower, ⟨hlift, hp⟩, ?_⟩
  intro other ⟨hother, _⟩
  exact kuhnFaceLiftCell_injective (hother.symm.trans hlift)

end FairDivision.FE
