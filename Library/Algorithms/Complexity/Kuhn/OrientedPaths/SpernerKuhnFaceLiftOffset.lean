import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftRoot

/-!
# Simple-root offsets of a lifted Kuhn cell

The prepended last root contributes the first offset. Subsequent roots
are exactly the lower-dimensional permutation, embedded in the old
coordinates. This is the main arithmetic input for cell validity.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The offset of a later lifted vertex on an old coordinate is the
prepended last root plus the corresponding lower-cell offset. -/
theorem kuhnFaceLiftOffset_castSucc {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 2)) (i : Fin (d + 2)) :
    voff (kuhnFaceLiftPerm σ) k.succ i.castSucc =
      root (Fin.last (d + 1)) i.castSucc + voff σ k i := by
  simp only [voff, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ, kuhnFaceLiftPerm_zero, kuhnFaceLiftPerm_succ,
    kuhnRoot_castSucc_castSucc]

/-- Old roots vanish on the new final coordinate, so only the prepended
last root contributes to the lifted offset there. -/
theorem kuhnFaceLiftOffset_last {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1)))
    (k : Fin (d + 2)) :
    voff (kuhnFaceLiftPerm σ) k.succ (Fin.last (d + 2)) = -1 := by
  simp only [voff, Finset.sum_filter]
  rw [Fin.sum_univ_succ]
  simp [Fin.val_succ, kuhnFaceLiftPerm_zero, kuhnFaceLiftPerm_succ,
    root_apply, Fin.val_last]
  apply Finset.sum_eq_zero
  intro x hx
  have hbound := (σ x).isLt
  split_ifs <;> omega

end FairDivision.FE
