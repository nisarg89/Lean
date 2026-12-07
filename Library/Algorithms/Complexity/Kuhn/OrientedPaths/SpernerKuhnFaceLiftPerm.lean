import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftBase
import Mathlib.GroupTheory.Perm.Fin

/-!
# Prepending the new last root to a Kuhn permutation

Mathlib's finite-permutation decomposition gives the exact permutation
needed to lift a lower-dimensional Kuhn cell to a higher simplex: the
new last root comes first, followed by the old roots in their order.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

noncomputable def kuhnFaceLiftPerm {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    Equiv.Perm (Fin (d + 2)) :=
  Equiv.Perm.decomposeFin'Symm (Fin.last (d + 1)) σ

@[simp] theorem kuhnFaceLiftPerm_zero {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    kuhnFaceLiftPerm σ 0 = Fin.last (d + 1) := by
  simp [kuhnFaceLiftPerm]

@[simp] theorem kuhnFaceLiftPerm_succ {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    kuhnFaceLiftPerm σ i.succ = (σ i).castSucc := by
  simp [kuhnFaceLiftPerm, Fin.succAbove_last]

end FairDivision.FE
