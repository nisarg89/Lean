import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftCell

/-!
# Explicit computable permutation and cell for a face lift

Mathlib's generic permutation prepend uses `Equiv.ofBijective` and is
noncomputable. For FE's final-root prepend, the inverse has a direct formula:
the final root goes to zero; every other root is cast below the final root,
passed through the stored old inverse, and shifted to a successor index.
The lifted base was already computable. The explicit data and its equality theorem have a focused Lean axiom audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A computable permutation that places the new last root first, then the
old roots in their original order. -/
def kuhnFaceLiftPermComputable {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) : Equiv.Perm (Fin (d + 2)) where
  toFun := Fin.cases (Fin.last (d + 1)) (fun j => (σ j).castSucc)
  invFun x := if hx : x = Fin.last (d + 1) then 0
    else (σ.symm (x.castPred hx)).succ
  left_inv := by
    intro x
    cases x using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.castSucc_ne_last]
  right_inv := by
    intro x
    by_cases hx : x = Fin.last (d + 1)
    · subst x
      simp
    · simp [hx, Fin.castSucc_castPred]

/-- The explicit permutation has the same forward fields as Mathlib's
abstract prepend-root permutation. -/
theorem kuhnFaceLiftPermComputable_eq {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) :
    kuhnFaceLiftPermComputable σ = kuhnFaceLiftPerm σ := by
  apply Equiv.ext
  intro x
  cases x using Fin.cases with
  | zero => simp [kuhnFaceLiftPermComputable]
  | succ j => simp [kuhnFaceLiftPermComputable]

/-- Lift a Kuhn cell with explicit computable data fields. The old validity
proof is reused in the erased proof field only. -/
def kuhnFaceLiftCellComputable {d q : ℕ}
    (c : Cell (d + 1) q) : Cell (d + 2) q where
  base := kuhnFaceLiftBase c
  perm := kuhnFaceLiftPermComputable c.perm
  sum_base := kuhnFaceLiftBase_sum c
  valid := by
    have hp := kuhnFaceLiftPermComputable_eq c.perm
    simpa only [hp, kuhnFaceLiftCell] using (kuhnFaceLiftCell c).valid

/-- The explicit lift agrees with the previously proved abstract lift. -/
theorem kuhnFaceLiftCellComputable_eq {d q : ℕ}
    (c : Cell (d + 1) q) :
    kuhnFaceLiftCellComputable c = kuhnFaceLiftCell c := by
  have hp := kuhnFaceLiftPermComputable_eq c.perm
  simp only [kuhnFaceLiftCellComputable, kuhnFaceLiftCell, hp]

end FairDivision.FE
