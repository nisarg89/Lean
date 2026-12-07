import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftBaseShift

/-!
# First vertex of the candidate higher-dimensional Kuhn cell

The shifted base plus the prepended final root is exactly the embedded
lower-dimensional base. This is the pointwise arithmetic bridge needed
before packaging the candidate as a valid Kuhn cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

theorem kuhnFaceLiftBase_first_offset {d q : ℕ}
    (c : Cell (d + 1) q) (i : Fin (d + 3)) :
    (kuhnFaceLiftBase c i : ℤ) +
        root (Fin.last (d + 1)) i =
      ((Fin.snoc (fun j : Fin (d + 2) => (c.base j : ℤ)) (0 : ℤ) : Fin (d + 3) → ℤ) i) := by
  have hpos := kuhnCell_base_last_pos c
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · by_cases hj : j = Fin.last (d + 1)
    · subst j
      simp [kuhnFaceLiftBase, root_apply, Fin.val_last] <;> omega
    · have hjval : j.val ≠ d + 1 := by
        intro heq
        exact hj (Fin.ext (by simpa using heq))
      simp [kuhnFaceLiftBase, root_apply, hj, Fin.val_last] <;> omega
  · simp [kuhnFaceLiftBase, root_apply, Fin.val_last]

end FairDivision.FE
