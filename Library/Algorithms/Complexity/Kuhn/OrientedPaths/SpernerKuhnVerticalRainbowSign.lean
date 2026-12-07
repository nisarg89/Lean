import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnVerticalDoorSign
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftDoor

/-!
# Vertical sign of a rainbow lower Kuhn cell

A rainbow cell's vertex colors form a permutation. Thus precisely one
vertex carries the top lower color, and the upper lifted boundary-door
sign equals the lower signed door opposite that vertex.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- The full coloring of a rainbow cell is surjective on its indexed
vertices. -/
theorem kuhnRainbowColor_surjective {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q)
    (hp : isPanchromatic (kuhnFaceColor C).color c.simplexVerts) :
    Function.Surjective (fun k : Fin (d + 2) =>
      (kuhnFaceColor C).color (c.vertex k)) := by
  intro row
  have hrow : row ∈ c.simplexVerts.image (kuhnFaceColor C).color := by
    rw [hp.2]
    exact Finset.mem_univ _
  obtain ⟨v, hv, hcolor⟩ := Finset.mem_image.mp hrow
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨k, hcolor⟩

/-- On a rainbow lower cell, the lifted upper boundary sign is precisely
its unique lower signed door value. -/
theorem kuhnSignedFacet_lift_zero_eq_rainbow_door {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q)
    (hp : isPanchromatic (kuhnFaceColor C).color c.simplexVerts) :
    ∃ m : Fin (d + 2),
      (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1) ∧
      kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 =
        kuhnSignedFacet (kuhnFaceColor C).color c m := by
  have hsurj := kuhnRainbowColor_surjective C c hp
  have hinj : Function.Injective (fun k : Fin (d + 2) =>
      (kuhnFaceColor C).color (c.vertex k)) :=
    (Finite.surjective_iff_bijective.mp hsurj).1
  obtain ⟨m, hm⟩ := hsurj (Fin.last (d + 1))
  refine ⟨m, hm, ?_⟩
  apply kuhnSignedFacet_lift_zero_eq_lower C c m hm
  intro k hk
  exact hinj (hk.trans hm.symm)

end FairDivision.FE
