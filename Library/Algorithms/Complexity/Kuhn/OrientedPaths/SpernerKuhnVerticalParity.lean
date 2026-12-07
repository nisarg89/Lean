import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalRainbowDoor

/-!
# Dimension parity reverses vertical door incidence

The raw signed door of a lower rainbow cell equals that of its higher
face lift. Multiplication by alternating dimension parity makes the two
incidences opposite, as required for a directed edge joining them.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Signed facet value with the parity of its cell dimension. -/
def kuhnParitySignedFacet {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  (-1 : ℤ) ^ d * kuhnSignedFacet color c m

/-- A rainbow lower cell has a door whose dimension-parity signed value is
the negative of its lifted higher zero-facet value. -/
theorem kuhnParitySignedFacet_lift_zero_opposite {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q)
    (hp : isPanchromatic (kuhnFaceColor C).color c.simplexVerts) :
    ∃ m : Fin (d + 2),
      isDoor (kuhnFaceColor C).color (facetVerts c m) ∧
      kuhnParitySignedFacet C.color (kuhnFaceLiftCell c) 0 =
        -kuhnParitySignedFacet (kuhnFaceColor C).color c m := by
  obtain ⟨m, hd, hs⟩ := kuhnRainbow_vertical_door C c hp
  refine ⟨m, hd, ?_⟩
  simp only [kuhnParitySignedFacet, hs]
  rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]
  ring

end FairDivision.FE
