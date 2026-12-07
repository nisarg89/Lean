import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorDetUnit

/-!
# A directly computable pair-comparison formula for a Kuhn door

For a genuine door, the colors of its indexed vertices are exactly the low
colors. Its determinant is therefore the product of pairwise color-order
comparisons. The definition below is meaningful for every facet, without a
proof that it is a door; it is intended as the finite arithmetic expression
used by a later effective pointer implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- Product of the ordered-pair color comparisons of a Kuhn facet. -/
def kuhnDoorColorComparisonSign {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  ((∏ j : Fin d, ∏ i ∈ Finset.Iio j,
      if color (c.vertex (m.succAbove i)) <
          color (c.vertex (m.succAbove j)) then (1 : ℤˣ) else -1) : ℤ)

/-- On a genuine door, the facet determinant equals the direct color-order
product. No permutation witness is needed to evaluate the right-hand side. -/
theorem kuhnDoor_det_eq_colorComparisonSign {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    kuhnFacetColorDet color c m =
      kuhnDoorColorComparisonSign color c m := by
  obtain ⟨σ, hlow, hdet⟩ := kuhnDoor_det_eq_sign color c m hdoor
  rw [hdet, σ.sign_eq_prod_prod_Iio]
  unfold kuhnDoorColorComparisonSign
  simp_rw [hlow, Fin.castPred_lt_castPred_iff]
  simp only [Units.coe_prod, apply_ite, Units.val_one, Units.coe_neg_one]

end FairDivision.FE
