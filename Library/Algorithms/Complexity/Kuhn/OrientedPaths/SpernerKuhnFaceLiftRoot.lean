import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftFirstVertex

/-!
# Simple-root coordinates under one-dimensional face inclusion

Old simple roots keep their values on old coordinates and vanish at the
new top coordinate. These formulas are the local part of the candidate
higher-cell offset identity.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnRoot_castSucc_castSucc {d : ℕ}
    (r : Fin (d + 1)) (i : Fin (d + 2)) :
    root r.castSucc i.castSucc = root r i := by
  rw [root_apply, root_apply]
  simp

theorem kuhnRoot_castSucc_last {d : ℕ}
    (r : Fin (d + 1)) :
    root r.castSucc (Fin.last (d + 2)) = 0 := by
  rw [root_apply]
  have hr := r.isLt
  simp only [Fin.val_castSucc, Fin.val_last]
  split_ifs <;> omega

end FairDivision.FE
