import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankMinorConverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A zero kernel coordinate forces a column-rank drop

This is the linear-algebra step in the FE few-ties argument. If a fixed
coordinate vanishes on every kernel vector, its matrix column is outside
the span of the other columns, so deleting it strictly lowers rank.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- If every vector in the kernel has zero coordinate `c`, deleting column
`c` strictly lowers the matrix rank. -/
theorem rank_delete_column_lt_of_kernel_coordinate_zero
    {K : Type*} [Field K]
    {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (M : Matrix R C K) (c : C)
    (h : ∀ z : C → K, M *ᵥ z = 0 → z c = 0) :
    (M.submatrix id (Subtype.val : {d : C // d ≠ c} → C)).rank < M.rank := by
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
  have hnot : M.col c ∉ S := by
    intro hmem
    obtain ⟨a, ha⟩ :=
      (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    let w : C → K := fun d => if hd : d = c then 0 else a ⟨d, hd⟩
    have hwc : w c = 0 := by simp [w]
    have hMw : M *ᵥ w = M.col c := by
      funext r
      have har := congrFun ha r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, Matrix.submatrix_apply] at har
      rw [Matrix.mulVec_apply_eq_sum,
        Fintype.sum_eq_add_sum_subtype_ne (fun d => M r d * w d) c]
      simp only [hwc, mul_zero, zero_add]
      have hw : ∀ d : C₀, w d.1 = a d := by
        intro d
        simp [w, d.2]
      simp only [Matrix.col_apply, hw]
      calc
        (∑ d : C₀, M r d.1 * a d) =
            ∑ d : C₀, a d * M r d.1 := by
          apply Finset.sum_congr rfl
          intro d _
          ring
        _ = M r c := har
    let z : C → K := Pi.single c 1 - w
    have hz : M *ᵥ z = 0 := by
      simp [z, Matrix.mulVec_sub, Matrix.mulVec_single_one, hMw]
    have hzc : z c = 1 := by simp [z, hwc]
    exact one_ne_zero (hzc.symm.trans (h z hz))
  have hct : M.col c ∈ T :=
    Submodule.subset_span ⟨c, rfl⟩
  have hne : S ≠ T := by
    intro heq
    exact hnot (heq.symm ▸ hct)
  have hlt : S < T := lt_of_le_of_ne hSle hne
  haveI : Module.Finite K T :=
    Module.Finite.span_of_finite K (Set.finite_range M.col)
  simp only [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank K S < Module.finrank K T
  exact Submodule.finrank_lt_finrank_of_lt hlt

end FairDivision.FE
