import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftColorMatrix
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnColorCofactor

/-!
# Full-color cofactor expansion for a lower Kuhn cell

Expanding the lower full-color determinant along its top-color row gives
the signed low-color facet determinants weighted by top-color occurrence.
This is the algebraic ingredient for vertical directed-door orientation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Removing the top-color row and one vertex column from the full-color
matrix recovers the ordinary low-color facet matrix. -/
theorem kuhnFullColorMatrix_submatrix {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) (m : Fin (d + 2)) :
    (kuhnFullColorMatrix C c).submatrix
      (Fin.last (d + 1)).succAbove m.succAbove =
      kuhnFacetColorMatrix (kuhnFaceColor C).color c m := by
  ext row col
  simp [kuhnFullColorMatrix, kuhnFacetColorMatrix,
    Fin.succAbove_last]

/-- Laplace expansion of the lower full-color determinant along its final
color row. -/
theorem kuhnFullColorMatrix_det_expand {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    (kuhnFullColorMatrix C c).det =
      ∑ m : Fin (d + 2),
        (-1 : ℤ) ^ (d + 1 + m.val) *
          (if (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1)
           then 1 else 0) *
          kuhnFacetColorDet (kuhnFaceColor C).color c m := by
  rw [Matrix.det_succ_row _ (Fin.last (d + 1))]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Fin.val_last, kuhnFullColorMatrix_submatrix,
    kuhnFacetColorDet, kuhnFullColorMatrix]

end FairDivision.FE
