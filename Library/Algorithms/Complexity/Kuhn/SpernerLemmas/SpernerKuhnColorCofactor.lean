import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorDetUnit

/-!
# Cofactor identity for signed Sperner doors in one Kuhn cell

The top row of the augmented color matrix is constant one. Expanding its
determinant along that row gives precisely the alternating sum of the
ordered low-color facet determinants. This is the algebraic starting point
for two-door cancellation in a nonrainbow cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Low-color indicator rows with one final constant row. -/
def kuhnAugmentedColorMatrix {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  fun row col =>
    if row = Fin.last d then 1
    else if color (c.vertex col) = row then 1 else 0

/-- The final row is constant one. -/
theorem kuhnAugmentedColorMatrix_last_row {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (col : Fin (d + 1)) :
    kuhnAugmentedColorMatrix color c (Fin.last d) col = 1 := by
  simp [kuhnAugmentedColorMatrix]

/-- Deleting the constant row and vertex column recovers the ordered
low-color facet matrix. -/
theorem kuhnAugmentedColorMatrix_submatrix {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) :
    (kuhnAugmentedColorMatrix color c).submatrix
      (Fin.last d).succAbove m.succAbove =
      kuhnFacetColorMatrix color c m := by
  ext row col
  simp [kuhnAugmentedColorMatrix, kuhnFacetColorMatrix,
    Fin.succAbove_last, Fin.castSucc_ne_last]

/-- Laplace expansion along the constant row is the alternating sum of
low-color facet determinants. -/
theorem kuhnAugmentedColorMatrix_det_expand {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q) :
    (kuhnAugmentedColorMatrix color c).det =
      ∑ m : Fin (d + 1),
        (-1 : ℤ) ^ (d + m.val) * kuhnFacetColorDet color c m := by
  rw [Matrix.det_succ_row _ (Fin.last d)]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Fin.val_last, kuhnAugmentedColorMatrix_last_row,
    one_mul, mul_one, kuhnAugmentedColorMatrix_submatrix, kuhnFacetColorDet]

end FairDivision.FE
