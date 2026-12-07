import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingProjection

/-!
# Fairness after deleting zero-valued dummy items

The manuscript's padding reduction removes the zero-valued dummies from a
balanced EF[1,1] allocation. Optional deletions of dummies are discarded;
the original-item corrections retain cardinality at most one.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem projectPaddedSet_mono {n m : ℕ}
    {S T : Finset (Fin (m + dummyCount n m))}
    (hST : S ⊆ T) : projectPaddedSet S ⊆ projectPaddedSet T := by
  intro g hg
  exact (mem_projectPaddedSet T g).mpr
    (hST ((mem_projectPaddedSet S g).mp hg))

private theorem canDeleteOne_projectPaddedSet {n m : ℕ}
    {D B : Finset (Fin (m + dummyCount n m))}
    (h : CanDeleteOne D B) :
    CanDeleteOne (projectPaddedSet D) (projectPaddedSet B) := by
  exact ⟨projectPaddedSet_mono h.1,
    (projectPaddedSet_card_le D).trans h.2⟩

/-- EF[1,1] survives deletion of universally zero-valued dummy items. -/
theorem ef11_projectPaddedAllocation {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (A : Allocation n (m + dummyCount n m))
    (hef : IsEF11 (additiveAsBundleValue (paddedValue v)) A) :
    IsEF11 (additiveAsBundleValue v) (projectPaddedAllocation A) := by
  intro i j
  obtain ⟨C, G, hC, hG, hcmp⟩ := hef i j
  refine ⟨projectPaddedSet C, projectPaddedSet G, ?_, ?_, ?_⟩
  · simpa only [projectPaddedSet_bundle] using
      canDeleteOne_projectPaddedSet hC
  · simpa only [projectPaddedSet_bundle] using
      canDeleteOne_projectPaddedSet hG
  · calc
      additiveAsBundleValue v i
          (bundle (projectPaddedAllocation A) i \ projectPaddedSet C) =
        additiveAsBundleValue (paddedValue v) i (bundle A i \ C) := by
          change (∑ g ∈ bundle (projectPaddedAllocation A) i \
            projectPaddedSet C, v i g) =
            ∑ g ∈ bundle A i \ C, paddedValue v i g
          rw [paddedValue_projectPaddedSet, projectPaddedSet_sdiff,
            projectPaddedSet_bundle]
      _ ≥ additiveAsBundleValue (paddedValue v) i (bundle A j \ G) := hcmp
      _ = additiveAsBundleValue v i
          (bundle (projectPaddedAllocation A) j \ projectPaddedSet G) := by
          change (∑ g ∈ bundle A j \ G, paddedValue v i g) =
            ∑ g ∈ bundle (projectPaddedAllocation A) j \
              projectPaddedSet G, v i g
          rw [paddedValue_projectPaddedSet, projectPaddedSet_sdiff,
            projectPaddedSet_bundle]

end FairDivision.FE
