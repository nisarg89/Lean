import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetColorDet

/-!
# Signed colored Kuhn facets

The signed value multiplies the cell's root-order orientation, the deletion
index parity, and the determinant of the ordered low-color matrix. Across a
shared facet the two cell presentations must have opposite signed values.
This is the local orientation condition for directed Sperner paths; it does
not yet establish within-cell door cancellation or a boundary source.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Oriented low-color value of a facet. It is zero when its low-color
indicator determinant vanishes. -/
def kuhnSignedFacet {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) : ℤ :=
  (kuhnCellSign c : ℤ) * (-1 : ℤ) ^ m.val * kuhnFacetColorDet color c m

/-- A middle-facet flip reverses the signed value at the common facet. -/
theorem kuhnSignedFacet_flip {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hm0 : 0 < m.val) (hmd : m.val < d)
    (hv : ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmd) m i) :
    kuhnSignedFacet color (flipCell c m hm0 hmd hv) m =
      -kuhnSignedFacet color c m := by
  simp only [kuhnSignedFacet, kuhnCellSign_flip,
    kuhnFacetColorDet_flip]
  simp only [Units.val_neg]
  ring

/-- A zero-to-last base shift reverses the signed value at the common
facet. -/
theorem kuhnSignedFacet_shift {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c : Cell (d + 1) q) (hv : ShiftValid c) :
    kuhnSignedFacet color (shiftCell c hv) (Fin.last (d + 1)) =
      -kuhnSignedFacet color c 0 := by
  simp only [kuhnSignedFacet, kuhnCellSign_shift,
    kuhnFacetColorDet_shift, Fin.val_last, Fin.val_zero, pow_zero, mul_one]
  have hsq : (-1 : ℤ) ^ d * (-1 : ℤ) ^ d = 1 := by
    rw [← pow_add]
    have hdd : d + d = 2 * d := by omega
    rw [hdd, pow_mul]
    norm_num
  push_cast
  rw [pow_succ]
  have hs2 : (-1 : ℤ) ^ d * ((-1 : ℤ) ^ d * -1) = -1 := by
    calc
      (-1 : ℤ) ^ d * ((-1 : ℤ) ^ d * -1) =
          ((-1 : ℤ) ^ d * (-1 : ℤ) ^ d) * -1 := by ring
      _ = -1 := by rw [hsq]; ring
  calc
    _ = (kuhnCellSign c : ℤ) *
        ((-1 : ℤ) ^ d * ((-1 : ℤ) ^ d * -1)) *
        kuhnFacetColorDet color c 0 := by ring
    _ = _ := by rw [hs2]; ring

/-- The inverse last-to-zero base shift also reverses the shared signed
facet value. -/
theorem kuhnSignedFacet_pred {d q : ℕ}
    (color : Pt (d + 1) q → Fin (d + 2))
    (c : Cell (d + 1) q) (hv : DownValid c) :
    kuhnSignedFacet color c (Fin.last (d + 1)) =
      -kuhnSignedFacet color (predCell c hv) 0 := by
  simpa only [shiftCell_predCell] using
    (kuhnSignedFacet_shift color (predCell c hv) (shiftValid_predCell c hv))

end FairDivision.FE
