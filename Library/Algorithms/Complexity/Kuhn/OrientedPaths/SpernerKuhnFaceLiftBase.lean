import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacePoint

/-!
# Base mass for lifting a Kuhn cell to the next simplex face

The final root removes one unit from the final barycentric coordinate.
Validity of the final vertex therefore guarantees that a lower-dimensional
cell has enough base mass for the canonical higher-dimensional lift.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnCell_base_last_pos {d q : ℕ}
    (c : Cell (d + 1) q) :
    0 < c.base (Fin.last (d + 1)) := by
  have hv := c.valid (Fin.last (d + 1)) (Fin.last (d + 1))
  rw [voff_last_eq_sum_root, sum_root] at hv
  have hne : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  simp [hne] at hv
  omega

end FairDivision.FE
