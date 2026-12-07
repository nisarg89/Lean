import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KernelColumnRankDrop
import Mathlib.Algebra.BigOperators.Field

/-!
# A nonzero kernel coordinate prevents a column-rank drop

This is the converse direction needed after comparison-minor specialization.
If the selected comparison equations admit a kernel vector with nonzero
weight coordinate, the corresponding column is a combination of the
remaining columns, so deleting it preserves matrix rank.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- If a kernel vector has nonzero coordinate `c`, deleting column `c`
does not change rank. -/
theorem rank_delete_column_eq_of_kernel_coordinate_ne_zero
    {K : Type*} [Field K]
    {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (M : Matrix R C K) (c : C) (z : C → K)
    (hz : M *ᵥ z = 0) (hzc : z c ≠ 0) :
    (M.submatrix id (Subtype.val : {d : C // d ≠ c} → C)).rank = M.rank := by
  classical
  let C₀ := {d : C // d ≠ c}
  let S : Submodule K (R → K) :=
    Submodule.span K (Set.range
      (M.submatrix id (Subtype.val : C₀ → C)).col)
  let T : Submodule K (R → K) := Submodule.span K (Set.range M.col)
  have hSle : S ≤ T := by
    apply Submodule.span_mono
    rintro x ⟨d, rfl⟩
    exact ⟨d.1, rfl⟩
  have hcol : M.col c ∈ S := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨fun d : C₀ => -(z d.1 / z c), ?_⟩
    funext r
    have hzrow := congrFun hz r
    rw [Matrix.mulVec_apply_eq_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun d => M r d * z d) c] at hzrow
    have hsum :
        (∑ d : C₀, M r d.1 * z d.1) = -(M r c * z c) := by
      simpa only [Pi.zero_apply] using
        (eq_neg_of_add_eq_zero_right hzrow)
    have hformula :
        (∑ d : C₀, -(z d.1 / z c) * M r d.1) = M r c := by
      calc
        (∑ d : C₀, -(z d.1 / z c) * M r d.1) =
            -(∑ d : C₀, M r d.1 * z d.1) / z c := by
          calc
            (∑ d : C₀, -(z d.1 / z c) * M r d.1) =
                ∑ d : C₀, -(M r d.1 * z d.1) / z c := by
              apply Finset.sum_congr rfl
              intro d _
              ring
            _ = -(∑ d : C₀, M r d.1 * z d.1) / z c := by
              simp only [div_eq_mul_inv]
              rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        _ = M r c := by
          rw [hsum]
          field_simp [hzc]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Matrix.submatrix_apply, id_eq] using hformula
  have hTle : T ≤ S := by
    apply Submodule.span_le.mpr
    rintro x ⟨d, rfl⟩
    by_cases hd : d = c
    · subst d
      exact hcol
    · apply Submodule.subset_span
      exact ⟨(⟨d, hd⟩ : C₀), rfl⟩
  have hEq : S = T := le_antisymm hSle hTle
  simp only [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank K S = Module.finrank K T
  rw [hEq]

end FairDivision.FE
