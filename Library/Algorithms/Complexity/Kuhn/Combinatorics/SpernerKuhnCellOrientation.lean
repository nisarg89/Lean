import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutation orientation of Kuhn top cells

A Kuhn cell's root-order permutation determines its orientation. Interior
facet flips reverse it; a base shift rotates the root order. These are the
geometric sign factors needed by a future directed Sperner door graph. This
module does not yet assign an orientation to a colored facet.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The orientation sign of the ordered simple-root directions of a Kuhn
cell. -/
def kuhnCellSign {d q : ℕ} (c : Cell d q) : ℤˣ :=
  Equiv.Perm.sign c.perm

/-- Swapping adjacent root directions reverses the cell orientation. -/
theorem kuhnCellSign_flip {d q : ℕ}
    (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmd : m.val < d)
    (hv : ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmd) m i) :
    kuhnCellSign (flipCell c m hm0 hmd hv) = -kuhnCellSign c := by
  have hne :
      (⟨m.val - 1, by omega⟩ : Fin d) ≠ ⟨m.val, hmd⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  simp [kuhnCellSign, flipCell, flipPerm, Equiv.Perm.sign_swap hne]

/-- Moving the first root to the last position changes orientation by the
sign of a cyclic rotation. -/
theorem kuhnCellSign_shift {d q : ℕ}
    (c : Cell (d + 1) q) (hv : ShiftValid c) :
    kuhnCellSign (shiftCell c hv) =
      kuhnCellSign c * (-1 : ℤˣ) ^ d := by
  simp [kuhnCellSign, shiftCell, shiftPerm]

/-- The inverse base shift has the same orientation factor. -/
theorem kuhnCellSign_pred {d q : ℕ}
    (c : Cell (d + 1) q) (hv : DownValid c) :
    kuhnCellSign (predCell c hv) =
      kuhnCellSign c * (-1 : ℤˣ) ^ d := by
  simp [kuhnCellSign, predCell, predPerm]

end FairDivision.FE
