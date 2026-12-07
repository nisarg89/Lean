import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreDual

/-!
# Normalizing rational owner-score certificates

The owner-score inequalities and row-sign conditions are homogeneous.
Multiplying a positive rational certificate by the sum of reciprocal weights
makes every weight at least one. This removes strict inequalities from the
finite system checked by the executable basis search.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A positive rational weight vector has a common positive scale making
all its coordinates at least one. -/
theorem exists_rational_weight_scale {n : ℕ} (hn : 0 < n)
    (α : Fin n → ℚ) (hα : ∀ i, 0 < α i) :
    ∃ c : ℚ, 0 < c ∧ ∀ i, 1 ≤ c * α i := by
  let c : ℚ := ∑ i : Fin n, (α i)⁻¹
  have hle (i : Fin n) : (α i)⁻¹ ≤ c :=
    Finset.single_le_sum
      (fun j _ => le_of_lt (inv_pos.mpr (hα j)))
      (Finset.mem_univ i)
  have hcpos : 0 < c :=
    lt_of_lt_of_le (inv_pos.mpr (hα (⟨0, hn⟩ : Fin n)))
      (hle (⟨0, hn⟩ : Fin n))
  refine ⟨c, hcpos, ?_⟩
  intro i
  have hmul := mul_le_mul_of_nonneg_right (hle i) (le_of_lt (hα i))
  have hid : (α i)⁻¹ * α i = 1 :=
    inv_mul_cancel₀ (ne_of_gt (hα i))
  nlinarith

/-- Any rational owner-score certificate can be scaled so that the strict
weight positivity rows become the weak rows `1 ≤ αᵢ`. -/
theorem exists_normalized_rational_owner_score_dual_of_fPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hfpo : IsConstrainedFPO (fun i g => (v i g : ℝ)) A) :
    ∃ α ξ : Fin n → ℚ,
      (∀ i, 1 ≤ α i) ∧
      (∀ i g,
        α i * v i g - ξ i ≤
          α (A g) * v (A g) g - ξ (A g)) ∧
      (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
      (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) := by
  obtain ⟨α, ξ, hα, hmax, hshort, hlong⟩ :=
    exists_rational_owner_score_dual_of_fPO hn v A hA hfpo
  obtain ⟨c, hc, hcα⟩ := exists_rational_weight_scale hn α hα
  refine ⟨(fun i => c * α i), (fun i => c * ξ i), hcα, ?_, ?_, ?_⟩
  · intro i g
    have h := hmax i g
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hc)
    nlinarith
  · intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (hshort i hi)
  · intro i hi
    exact mul_nonneg (le_of_lt hc) (hlong i hi)

end FairDivision.FE
