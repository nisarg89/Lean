import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropFirstRoot

/-!
# Recovering the lower root order from a boundary Kuhn cell

Mathlib's finite-permutation decomposition recovers the tail root order
once the higher cell's first root is known to be the final simple root.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Tail permutation in Mathlib's prepend-root decomposition. -/
noncomputable def kuhnFaceDropPerm {d q : ℕ}
    (c : Cell (d + 2) q) : Equiv.Perm (Fin (d + 1)) :=
  (Equiv.Perm.decomposeFin' c.perm).2

/-- A higher cell beginning with the final root has exactly the
preprended-root permutation of its extracted tail. -/
theorem kuhnFaceLiftPerm_drop {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1)) :
    kuhnFaceLiftPerm (kuhnFaceDropPerm c) = c.perm := by
  let e := (Equiv.Perm.decomposeFin' :
    Equiv.Perm (Fin (d + 2)) ≃
      Fin (d + 2) × Equiv.Perm (Fin (d + 1)))
  have hform (p : Fin (d + 2) × Equiv.Perm (Fin (d + 1))) :
      (e.symm p) 0 = p.1 := by
    rcases p with ⟨i, σ⟩
    change (Equiv.Perm.decomposeFin'Symm i σ) 0 = i
    rfl
  have hzero : (e c.perm).1 = Fin.last (d + 1) := by
    calc
      (e c.perm).1 = (e.symm (e c.perm)) 0 := (hform (e c.perm)).symm
      _ = c.perm 0 := congrArg
        (fun σ : Equiv.Perm (Fin (d + 2)) => σ 0)
        (e.symm_apply_apply c.perm)
      _ = Fin.last (d + 1) := hfirst
  change Equiv.Perm.decomposeFin'Symm (Fin.last (d + 1)) (e c.perm).2 = c.perm
  rw [← hzero]
  exact e.symm_apply_apply c.perm

end FairDivision.FE
