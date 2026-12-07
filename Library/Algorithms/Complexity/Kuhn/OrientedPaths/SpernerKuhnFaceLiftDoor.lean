import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftColorMatrix
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorBridge
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorDetUnit

/-!
# Boundary-door equivalence for the nested-face Kuhn lift

The higher cell's zero facet is a door exactly when the lower cell is
fully labeled under the restricted coloring. This is the geometric
condition for moving a directed path between adjacent dimensions.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

private theorem finset_image_castSucc_univ (d : ℕ) :
    (Finset.univ : Finset (Fin (d + 2))).image Fin.castSucc =
      (Finset.univ : Finset (Fin (d + 3))).erase (Fin.last (d + 2)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
  · intro hz
    have hnot := (Finset.mem_erase.mp hz).1
    rcases Fin.eq_castSucc_or_eq_last z with ⟨i, hi⟩ | hlast
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
    · exact False.elim (hnot hlast)

private theorem kuhnFaceLift_color_image {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    (facetVerts (kuhnFaceLiftCell c) 0).image C.color =
      (c.simplexVerts.image (kuhnFaceColor C).color).image Fin.castSucc := by
  calc
    (facetVerts (kuhnFaceLiftCell c) 0).image C.color =
        c.simplexVerts.image (fun p => C.color (kuhnFaceEmbed p)) := by
          rw [kuhnFaceLiftCell_facet_zero, Finset.image_image]
          rfl
    _ = c.simplexVerts.image
        (fun p => ((kuhnFaceColor C).color p).castSucc) := by
          apply Finset.image_congr
          intro p _
          exact (kuhnFaceColor_castSucc C p).symm
    _ = (c.simplexVerts.image (kuhnFaceColor C).color).image Fin.castSucc := by
          rw [Finset.image_image]
          rfl

/-- A lower cell is rainbow precisely when its unique incident higher
cell sees that lower cell as a top-color-face door. -/
theorem kuhnFaceLift_zero_door_iff_panchromatic {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    isDoor C.color (facetVerts (kuhnFaceLiftCell c) 0) ↔
      isPanchromatic (kuhnFaceColor C).color c.simplexVerts := by
  constructor
  · intro hd
    refine ⟨c.simplexVerts_card, ?_⟩
    apply (Finset.image_injective (Fin.castSucc_injective (d + 2)))
    calc
      (c.simplexVerts.image (kuhnFaceColor C).color).image Fin.castSucc =
          (facetVerts (kuhnFaceLiftCell c) 0).image C.color :=
            (kuhnFaceLift_color_image C c).symm
      _ = (Finset.univ : Finset (Fin (d + 3))).erase (Fin.last (d + 2)) := hd.2
      _ = (Finset.univ : Finset (Fin (d + 2))).image Fin.castSucc :=
            (finset_image_castSucc_univ d).symm
  · intro hp
    refine ⟨facetVerts_card (kuhnFaceLiftCell c) 0, ?_⟩
    calc
      (facetVerts (kuhnFaceLiftCell c) 0).image C.color =
          (c.simplexVerts.image (kuhnFaceColor C).color).image Fin.castSucc :=
            kuhnFaceLift_color_image C c
      _ = (Finset.univ : Finset (Fin (d + 2))).image Fin.castSucc := by rw [hp.2]
      _ = (Finset.univ : Finset (Fin (d + 3))).erase (Fin.last (d + 2)) :=
            finset_image_castSucc_univ d

/-- A rainbow lower cell contributes a nonzero color determinant at its
unique incident higher boundary door. -/
theorem kuhnFullColorDet_ne_zero_of_panchromatic {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q)
    (hp : isPanchromatic (kuhnFaceColor C).color c.simplexVerts) :
    (kuhnFullColorMatrix C c).det ≠ 0 := by
  have hd : isDoor C.color (facetVerts (kuhnFaceLiftCell c) 0) :=
    (kuhnFaceLift_zero_door_iff_panchromatic C c).2 hp
  rw [← kuhnFacetColorDet_lift_zero]
  exact kuhnDoor_det_ne_zero C.color (kuhnFaceLiftCell c) 0 hd

/-- The lower cell is fully labeled exactly when its full-color indicator
matrix has nonzero determinant. -/
theorem kuhnFullColorDet_ne_zero_iff_panchromatic {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    (kuhnFullColorMatrix C c).det ≠ 0 ↔
      isPanchromatic (kuhnFaceColor C).color c.simplexVerts := by
  constructor
  · intro hdet
    have hd : isDoor C.color (facetVerts (kuhnFaceLiftCell c) 0) :=
      kuhnFacetColorDet_ne_zero_implies_door C.color (kuhnFaceLiftCell c) 0
        (by simpa only [kuhnFacetColorDet_lift_zero] using hdet)
    exact (kuhnFaceLift_zero_door_iff_panchromatic C c).1 hd
  · exact kuhnFullColorDet_ne_zero_of_panchromatic C c

end FairDivision.FE
