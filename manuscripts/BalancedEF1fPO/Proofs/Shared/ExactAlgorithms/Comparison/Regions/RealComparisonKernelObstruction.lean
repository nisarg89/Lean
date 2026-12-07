import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericComparisonRankDrop
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KernelColumnRankPreservation
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankFieldEmbedding
import Mathlib.Data.Real.Basic

/-!
# The generic few-ties obstruction over real supporting weights

The rational table obtained from the generic-minor perturbation has the
same relevant ranks over `ℝ`, since the rational-to-real field map is
injective. Thus an oversized selected tie system cannot be supported by
strictly positive real welfare weights.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- The rank of every rational comparison submatrix is unchanged when its
entries are cast to real numbers. -/
theorem real_comparison_rank_submatrix_eq_rational
    {n m : ℕ} (anchor : Fin n) (v : Fin n → Fin m → ℚ)
    {A B : Type*} [Fintype A] [Fintype B]
    (rows : A → ComparisonEquationRow n m)
    (cols : B → ComparisonEquationColumn n anchor) :
    ((comparisonEquationMatrix (fun i g => (v i g : ℝ)) anchor).submatrix
      rows cols).rank =
      ((comparisonEquationMatrix v anchor).submatrix rows cols).rank := by
  have h := rank_submatrix_map_eq_of_injective_field_hom
    (Rat.castHom ℝ) (Rat.cast_injective (α := ℝ))
    (comparisonEquationMatrix v anchor) rows cols
  rw [comparisonEquationMatrix_map] at h
  simpa only [Rat.coe_castHom] using h

/-- At a rational table realizing the generic comparison-minor pattern,
an oversized selected tie system has no real kernel vector with every
welfare-weight coordinate nonzero. -/
theorem selected_real_kernel_has_zero_weight
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (hlarge : m + 2 * (n - 1) < E.card)
    (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (z : ComparisonEquationColumn n anchor → ℝ)
    (hz : ((comparisonEquationMatrix (fun i g => (v i g : ℝ)) anchor).submatrix
      (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
      id) *ᵥ z = 0) :
    ∃ i : Fin n, z (Sum.inl i) = 0 := by
  classical
  obtain ⟨i, hdropQ⟩ := exists_rational_weight_column_rank_drop
    anchor E base hbase hlarge v hv
  let c : ComparisonEquationColumn n anchor := Sum.inl i
  have hdel := real_comparison_rank_submatrix_eq_rational anchor v
    (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
    (Subtype.val : {d : ComparisonEquationColumn n anchor // d ≠ c} →
      ComparisonEquationColumn n anchor)
  have hfull := real_comparison_rank_submatrix_eq_rational anchor v
    (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m) id
  have hdropR :
      ((comparisonEquationMatrix (fun a g => (v a g : ℝ)) anchor).submatrix
        (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
        (Subtype.val : {d : ComparisonEquationColumn n anchor // d ≠ c} →
          ComparisonEquationColumn n anchor)).rank <
      ((comparisonEquationMatrix (fun a g => (v a g : ℝ)) anchor).submatrix
        (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
        id).rank := by
    rw [hdel, hfull]
    simpa [c] using hdropQ
  by_contra hnone
  have hzi : z c ≠ 0 := by
    intro hi
    exact hnone ⟨i, hi⟩
  have heq := rank_delete_column_eq_of_kernel_coordinate_ne_zero
    ((comparisonEquationMatrix (fun a g => (v a g : ℝ)) anchor).submatrix
      (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
      id) c z hz hzi
  exact (Nat.ne_of_lt hdropR)
    (by simpa only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] using heq)

end FairDivision.FE
