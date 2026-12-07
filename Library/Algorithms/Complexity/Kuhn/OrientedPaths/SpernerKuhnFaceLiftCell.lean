import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftOffset

/-!
# A higher-dimensional Kuhn cell incident to a lower face cell

The shifted base and prepended-root permutation form a valid Kuhn cell.
Its first step enters the old top-color-zero face at the lower cell's
base point; the remaining steps follow that lower cell there.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

noncomputable def kuhnFaceLiftCell {d q : ℕ}
    (c : Cell (d + 1) q) : Cell (d + 2) q where
  base := kuhnFaceLiftBase c
  perm := kuhnFaceLiftPerm c.perm
  sum_base := kuhnFaceLiftBase_sum c
  valid := by
    intro k i
    cases k using Fin.cases with
    | zero =>
        have h : (0 : ℤ) ≤ (kuhnFaceLiftBase c i : ℤ) := Nat.cast_nonneg _
        simpa [voff] using h
    | succ k =>
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · rw [kuhnFaceLiftOffset_castSucc]
          have h := c.valid k j
          have hbase := kuhnFaceLiftBase_first_offset c j.castSucc
          simp only [Fin.snoc_castSucc] at hbase
          omega
        · rw [kuhnFaceLiftBase_last, kuhnFaceLiftOffset_last]
          norm_num

end FairDivision.FE
