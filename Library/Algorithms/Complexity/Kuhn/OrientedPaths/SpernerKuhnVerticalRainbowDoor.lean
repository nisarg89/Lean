import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalRainbowSign
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnTwoDoorSigns

/-!
# The vertical door is the rainbow cell's lower door

The full-color determinant of a rainbow lower cell is nonzero. The
vertical sign equality therefore identifies its unique lower-color door.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A rainbow lower cell has a top-colored omitted vertex whose facet is
a door, and its signed value is the lifted upper boundary-door value. -/
theorem kuhnRainbow_vertical_door {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q)
    (hp : isPanchromatic (kuhnFaceColor C).color c.simplexVerts) :
    ∃ m : Fin (d + 2),
      isDoor (kuhnFaceColor C).color (facetVerts c m) ∧
      kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 =
        kuhnSignedFacet (kuhnFaceColor C).color c m := by
  obtain ⟨m, _, hs⟩ := kuhnSignedFacet_lift_zero_eq_rainbow_door C c hp
  have hd : isDoor C.color (facetVerts (kuhnFaceLiftCell c) 0) :=
    (kuhnFaceLift_zero_door_iff_panchromatic C c).2 hp
  have hne : kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 ≠ 0 :=
    (kuhnSignedFacet_ne_zero_iff_door C.color (kuhnFaceLiftCell c) 0).2 hd
  have hneLower : kuhnSignedFacet (kuhnFaceColor C).color c m ≠ 0 := by
    rw [hs] at hne
    exact hne
  exact ⟨m,
    (kuhnSignedFacet_ne_zero_iff_door (kuhnFaceColor C).color c m).1 hneLower,
    hs⟩

end FairDivision.FE
