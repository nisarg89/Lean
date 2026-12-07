import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetColorMatrix

/-!
# Determinant of the ordered low-color facet matrix

For a door, this determinant is the parity of the low-color order. The
matrix-transport lemmas already imply determinant transport across shared
facets. The nonzero criterion and cancellation of two signed doors are
separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Signed low-color order of a Kuhn facet, represented as an integer
determinant of its indicator matrix. -/
def kuhnFacetColorDet {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  (kuhnFacetColorMatrix color c m).det

/-- Interior flips preserve the facet's ordered low-color determinant. -/
theorem kuhnFacetColorDet_flip {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hm0 : 0 < m.val) (hmd : m.val < d)
    (hv : ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmd) m i) :
    kuhnFacetColorDet color (flipCell c m hm0 hmd hv) m =
      kuhnFacetColorDet color c m := by
  exact congrArg Matrix.det (kuhnFacetColorMatrix_flip color c m hm0 hmd hv)

/-- A base shift preserves the common extreme facet's ordered low-color
determinant. -/
theorem kuhnFacetColorDet_shift {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c : Cell (d + 1) q) (hv : ShiftValid c) :
    kuhnFacetColorDet color (shiftCell c hv) (Fin.last (d + 1)) =
      kuhnFacetColorDet color c 0 := by
  exact congrArg Matrix.det (kuhnFacetColorMatrix_shift color c hv)

end FairDivision.FE
