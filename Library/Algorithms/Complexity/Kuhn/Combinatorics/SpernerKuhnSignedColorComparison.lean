import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorColorSign
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellSignComparison
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting

/-!
# Pair-comparison orientation of a directed Kuhn door

The raw incidence sign used by the nested Sperner graph is the cell's root
permutation sign times facet deletion parity times the direct color-pair
comparison product. This identity is restricted to genuine doors. The right
side avoids a general determinant evaluation, but no machine-step bound is
claimed here.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- An arithmetic expression for oriented facet sign using color comparisons
in place of a determinant. It is defined for every facet. -/
def kuhnSignedFacetColorComparison {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  kuhnCellSignComparison c * (-1 : ℤ) ^ m.val *
    kuhnDoorColorComparisonSign color c m

/-- The pair-comparison expression agrees with the signed incidence value
on every door. -/
theorem kuhnSignedFacet_eq_colorComparison_of_door {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hdoor : isDoor color (facetVerts c m)) :
    kuhnSignedFacet color c m =
      kuhnSignedFacetColorComparison color c m := by
  unfold kuhnSignedFacet kuhnSignedFacetColorComparison
  rw [← kuhnCellSign_eq_comparison c,
    kuhnDoor_det_eq_colorComparisonSign color c m hdoor]

/-- The nested graph's signed port uses the same direct color-comparison
expression whenever the port is a genuine door. -/
theorem KuhnNestedColoring.rawSignedPort_eq_colorComparison_of_door
    {n q : ℕ} (C : KuhnNestedColoring n q)
    (p : KuhnNestedPort n q) (hdoor : C.isDoor p) :
    C.rawSignedPort p =
      kuhnSignedFacetColorComparison (C.color p.1).color p.2.1 p.2.2 := by
  change kuhnSignedFacet (C.color p.1).color p.2.1 p.2.2 = _
  exact kuhnSignedFacet_eq_colorComparison_of_door
    (C.color p.1).color p.2.1 p.2.2 hdoor

end FairDivision.FE
