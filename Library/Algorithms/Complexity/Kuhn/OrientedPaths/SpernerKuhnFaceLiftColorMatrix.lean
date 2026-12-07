import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftOrientation
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetColorDet
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedFacet

/-!
# Color order on the nested-face Kuhn facet

The upper cell's zero-facet low-color matrix is exactly the full-color
indicator matrix of the lower cell under the restricted coloring. This
identifies the cross-dimensional door condition without a new determinant
calculation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Full-color indicator matrix for all ordered vertices of a lower cell. -/
def kuhnFullColorMatrix {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
  fun row col =>
    if (kuhnFaceColor C).color (c.vertex col) = row then 1 else 0

/-- The ordered color matrix of the upper zero facet is the lower full
color matrix. -/
theorem kuhnFacetColorMatrix_lift_zero {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    kuhnFacetColorMatrix C.color (kuhnFaceLiftCell c) 0 =
      kuhnFullColorMatrix C c := by
  funext row col
  simp only [kuhnFacetColorMatrix, kuhnFullColorMatrix,
    Fin.succAbove_zero, kuhnFaceLiftCell_vertex_succ]
  rw [← kuhnFaceColor_castSucc C (c.vertex col)]
  simp

/-- The same identity holds after taking the integer determinant. -/
theorem kuhnFacetColorDet_lift_zero {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    kuhnFacetColorDet C.color (kuhnFaceLiftCell c) 0 =
      (kuhnFullColorMatrix C c).det := by
  exact congrArg Matrix.det (kuhnFacetColorMatrix_lift_zero C c)

/-- The signed upper boundary door equals the lower full-color determinant,
with the explicit parity factor from prepending the new last root. -/
theorem kuhnSignedFacet_lift_zero {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 =
      (-1 : ℤ) ^ (d + 1) *
        ((kuhnCellSign c : ℤ) * (kuhnFullColorMatrix C c).det) := by
  simp [kuhnSignedFacet, kuhnFacetColorDet_lift_zero,
    kuhnFaceLiftCell_sign]
  ring

end FairDivision.FE
