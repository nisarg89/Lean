import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellOrientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ordered color matrix of a Kuhn facet

Rows index the low colors; columns enumerate the facet vertices in their
natural cell order. Its determinant is zero unless the facet has every low
color exactly once. This module starts with the geometric transport needed
for adjacent cells to assign consistent signed doors.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The low-color indicator matrix of the facet obtained by deleting cell
vertex `m`. -/
def kuhnFacetColorMatrix {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : Matrix (Fin d) (Fin d) ℤ :=
  fun row col =>
    if color (c.vertex (m.succAbove col)) = row.castSucc then 1 else 0

/-- The color matrix of an interior facet is unchanged by the adjacent
permutation flip, because every retained vertex is unchanged. -/
theorem kuhnFacetColorMatrix_flip {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hm0 : 0 < m.val) (hmd : m.val < d)
    (hv : ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmd) m i) :
    kuhnFacetColorMatrix color (flipCell c m hm0 hmd hv) m =
      kuhnFacetColorMatrix color c m := by
  funext row col
  simp only [kuhnFacetColorMatrix]
  rw [flipCell_vertex_eq c m hm0 hmd hv (m.succAbove col)
    (Fin.succAbove_ne m col)]

/-- Across a base shift, the zero facet of the original cell and the last
facet of the shifted cell have the same ordered vertices and color matrix. -/
theorem kuhnFacetColorMatrix_shift {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c : Cell (d + 1) q) (hv : ShiftValid c) :
    kuhnFacetColorMatrix color (shiftCell c hv) (Fin.last (d + 1)) =
      kuhnFacetColorMatrix color c 0 := by
  funext row col
  simp only [kuhnFacetColorMatrix, Fin.succAbove_last, Fin.succAbove_zero]
  have hk : (col.castSucc : Fin (d + 2)) ≠ Fin.last (d + 1) :=
    Fin.castSucc_ne_last col
  have hi : (col.castSucc + 1 : Fin (d + 2)) = col.succ := by
    apply Fin.ext
    rw [Fin.val_add_one, if_neg hk, Fin.val_succ, Fin.val_castSucc]
  rw [shiftCell_vertex c hv col.castSucc hk, hi]
  rfl

end FairDivision.FE
