import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftRoot

/-!
# Computable forward fields of the nested-face permutation

The mathematical lift uses Mathlib's noncomputable permutation equivalence.
Its forward coordinate list has a direct executable description: emit the
new last root, then copy each old root index into the extended range.
This does not by itself establish a Boolean-circuit gate bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Forward permutation fields for the face lift, computed without an
inverse-permutation choice. -/
def kuhnFaceLiftPermFields {d : ℕ}
    (σ : Fin (d + 1) → Fin (d + 1)) : Fin (d + 2) → Fin (d + 2) :=
  Fin.cases (Fin.last (d + 1)) (fun j => (σ j).castSucc)

@[simp] theorem kuhnFaceLiftPermFields_zero {d : ℕ}
    (σ : Fin (d + 1) → Fin (d + 1)) :
    kuhnFaceLiftPermFields σ 0 = Fin.last (d + 1) := rfl

@[simp] theorem kuhnFaceLiftPermFields_succ {d : ℕ}
    (σ : Fin (d + 1) → Fin (d + 1)) (j : Fin (d + 1)) :
    kuhnFaceLiftPermFields σ j.succ = (σ j).castSucc := rfl

/-- The executable forward fields agree with the reference permutation. -/
theorem kuhnFaceLiftPermFields_eq {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 2)) :
    kuhnFaceLiftPermFields σ j = kuhnFaceLiftPerm σ j := by
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp

end FairDivision.FE
