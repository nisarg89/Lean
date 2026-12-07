import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropPerm

/-!
# Explicit forward fields of the lower face permutation

The mathematical lower-cell extraction uses Mathlib's noncomputable finite
permutation decomposition. On the boundary face, each forward field of that
lower permutation is simply the corresponding tail field of the higher
permutation with its unused last root removed. This is the field identity
needed by a later effective vertical pointer; it is not a machine-cost proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- When the higher cell starts with the new last root, its remaining root
fields avoid that root and can be read as lower-dimensional fields. -/
theorem kuhnFaceDropPerm_tail_ne_last {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1))
    (j : Fin (d + 1)) :
    c.perm j.succ ≠ Fin.last (d + 1) := by
  intro hlast
  have hidx : j.succ = (0 : Fin (d + 2)) :=
    c.perm.injective (hlast.trans hfirst.symm)
  exact (Fin.succ_ne_zero j) hidx

/-- Every lower forward-permutation field is the corresponding higher tail
field cast below the last root. -/
theorem kuhnFaceDropPerm_field_eq {d q : ℕ}
    (c : Cell (d + 2) q)
    (hfirst : c.perm 0 = Fin.last (d + 1))
    (j : Fin (d + 1)) :
    (kuhnFaceDropPerm c) j =
      (c.perm j.succ).castPred
        (kuhnFaceDropPerm_tail_ne_last c hfirst j) := by
  have hperm := kuhnFaceLiftPerm_drop c hfirst
  have hfield : ((kuhnFaceDropPerm c) j).castSucc = c.perm j.succ := by
    have h := congrArg (fun σ : Equiv.Perm (Fin (d + 2)) => σ j.succ) hperm
    simpa using h
  apply Fin.castSucc_injective
  simpa only [Fin.castSucc_castPred] using hfield

end FairDivision.FE
