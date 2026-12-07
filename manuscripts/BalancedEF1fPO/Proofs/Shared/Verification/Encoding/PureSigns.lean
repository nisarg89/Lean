import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Existence

/-!
# Goods and chores specialization

For one-sign additive valuations, the two optional deletions in EF[1,1]
reduce to one deletion. This is the paper's `cor:pure-sign` consequence.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- EF1 permits deletion of at most one item from one of the two compared
bundles. -/
def IsEF1 {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) : Prop :=
  ∀ i j : Fin n,
    ∃ C G : Finset (Fin m),
      CanDeleteOne C (bundle A i) ∧ CanDeleteOne G (bundle A j) ∧
      (C = ∅ ∨ G = ∅) ∧
      additiveValue v i (bundle A i \ C) ≥
        additiveValue v i (bundle A j \ G)

private theorem value_mono_of_nonneg {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, 0 ≤ v i g)
    (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    additiveValue v i S ≤ additiveValue v i T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (by intro g hgT hgS; exact hval i g)

private theorem value_anti_of_nonpos {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, v i g ≤ 0)
    (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    additiveValue v i T ≤ additiveValue v i S := by
  exact Finset.sum_le_sum_of_subset_of_nonpos hST
    (by intro g hgT hgS; exact hval i g)

/-- In a goods instance, deleting an own item cannot help to eliminate envy. -/
theorem ef1_of_ef11_goods {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, 0 ≤ v i g)
    (A : Allocation n m)
    (hef : IsEF11 (additiveAsBundleValue v) A) : IsEF1 v A := by
  intro i j
  obtain ⟨C, G, hC, hG, hcmp⟩ := hef i j
  refine ⟨∅, G, canDeleteOne_empty _, hG, Or.inl rfl, ?_⟩
  simpa only [additiveAsBundleValue, Finset.sdiff_empty] using
    le_trans hcmp (value_mono_of_nonneg v hval i Finset.sdiff_subset)

/-- In a chores instance, deleting a target item cannot help to eliminate envy. -/
theorem ef1_of_ef11_chores {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, v i g ≤ 0)
    (A : Allocation n m)
    (hef : IsEF11 (additiveAsBundleValue v) A) : IsEF1 v A := by
  intro i j
  obtain ⟨C, G, hC, hG, hcmp⟩ := hef i j
  refine ⟨C, ∅, hC, canDeleteOne_empty _, Or.inr rfl, ?_⟩
  simpa only [additiveAsBundleValue, Finset.sdiff_empty] using
    le_trans (value_anti_of_nonpos v hval i Finset.sdiff_subset) hcmp

/-- The Section 3 result specializes to balanced EF1 and constrained fPO
for additive goods. -/
theorem exists_balanced_ef1_fpo_goods (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, 0 ≤ v i g) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsEF1 v A ∧
      IsConstrainedFPO v A ∧ (n ∣ m → IsSwapEF v A) := by
  obtain ⟨A, hbal, hef, hfpo, hswap⟩ := exists_balanced_ef11_fpo n m hn v
  exact ⟨A, hbal, ef1_of_ef11_goods v hval A hef, hfpo, hswap⟩

/-- The analogous specialization for additive chores. -/
theorem exists_balanced_ef1_fpo_chores (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (hval : ∀ i g, v i g ≤ 0) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsEF1 v A ∧
      IsConstrainedFPO v A ∧ (n ∣ m → IsSwapEF v A) := by
  obtain ⟨A, hbal, hef, hfpo, hswap⟩ := exists_balanced_ef11_fpo n m hn v
  exact ⟨A, hbal, ef1_of_ef11_chores v hval A hef, hfpo, hswap⟩

end FairDivision.FE
