import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropVertex
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftUnique

/-!
# Converse to the Kuhn boundary-face lift

The retained upper vertices are exactly the embedded extracted-lower
vertices. The existing unique-incidence theorem then reconstructs the
entire higher cell, without comparing proof fields in the `Cell` structure.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The upper zero facet is the embedded simplex of the extracted lower
cell. -/
theorem kuhnFaceDropCell_facet {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0) :
    facetVerts c 0 =
      (kuhnFaceDropCell c hface).simplexVerts.image kuhnFaceEmbed := by
  calc
    facetVerts c 0 =
        (Finset.univ : Finset (Fin (d + 2))).image
          (fun k => c.vertex k.succ) := by
            rw [kuhnFacetVerts_eq_image_succAbove]
            simp only [Fin.succAbove_zero]
    _ = (Finset.univ : Finset (Fin (d + 2))).image
          (fun k => kuhnFaceEmbed ((kuhnFaceDropCell c hface).vertex k)) := by
            apply Finset.image_congr
            intro k _
            exact kuhnFaceDropCell_vertex c hface k
    _ = (kuhnFaceDropCell c hface).simplexVerts.image kuhnFaceEmbed := by
          simp only [Cell.simplexVerts, Finset.image_image, Function.comp_def]

/-- Every higher cell with a zero facet on the old face is the canonical
lift of its extracted lower cell. -/
theorem kuhnFaceDropCell_lift_eq {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0) :
    kuhnFaceLiftCell (kuhnFaceDropCell c hface) = c := by
  have heq : facetVerts (kuhnFaceLiftCell (kuhnFaceDropCell c hface)) 0 =
      facetVerts c 0 := by
    rw [kuhnFaceLiftCell_facet_zero]
    exact (kuhnFaceDropCell_facet c hface).symm
  exact (kuhnFaceLiftCell_unique_incident
    (kuhnFaceDropCell c hface) c 0 heq).symm

end FairDivision.FE
