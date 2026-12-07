import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotGroups
import FairDivision.Computation.Optimization.Convexity.SignedPrefixSplit

/-!
# The flow's sign classes equal the manuscript's price groups

Feasibility fixes each item's sign from its exact rational price. Rational
order is preserved by the embedding into reals, so the groups used by the
rational slot flow are exactly the two groups in the real signed-prefix
potential. Zero prices follow the manuscript's positive-side tie rule.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The positive-price slot group of one agent is the nonnegative-price
part of her projected bundle. -/
theorem spernerSignedSlotItems_true_eq_nonneg {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (p : Fin m → ℚ) (hS : S.Feasible p) (i : Fin n) :
    spernerSignedSlotItems S i true =
      (bundle S.allocation i).filter (fun g => 0 ≤ (p g : ℝ)) := by
  ext g
  constructor
  · intro hg
    have hpair := (Finset.mem_filter.mp hg).2
    have hsign : spernerPriceSign p g = true := by
      rw [← hS.2.1 g]
      exact hpair.2
    have hp : 0 ≤ p g := by
      simpa [spernerPriceSign] using hsign
    exact Finset.mem_filter.mpr
      ⟨spernerSignedSlotItems_subset_bundle S i true hg,
        by exact_mod_cast hp⟩
  · intro hg
    have hi : (S.slot g).1 = i := by
      have hbundle := (Finset.mem_filter.mp hg).1
      change g ∈ (Finset.univ : Finset (Fin m)).filter
        (fun h => (S.slot h).1 = i) at hbundle
      exact (Finset.mem_filter.mp hbundle).2
    have hp : 0 ≤ p g := by
      have hr := (Finset.mem_filter.mp hg).2
      exact_mod_cast hr
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ g, hi,
      by rw [hS.2.1 g]; simp [spernerPriceSign, hp]⟩

/-- The negative-price slot group is the strictly negative-price part of
that same bundle. -/
theorem spernerSignedSlotItems_false_eq_neg {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (p : Fin m → ℚ) (hS : S.Feasible p) (i : Fin n) :
    spernerSignedSlotItems S i false =
      (bundle S.allocation i).filter (fun g => (p g : ℝ) < 0) := by
  ext g
  constructor
  · intro hg
    have hpair := (Finset.mem_filter.mp hg).2
    have hsign : spernerPriceSign p g = false := by
      rw [← hS.2.1 g]
      exact hpair.2
    have hp : p g < 0 := by
      simpa [spernerPriceSign, not_le] using hsign
    exact Finset.mem_filter.mpr
      ⟨spernerSignedSlotItems_subset_bundle S i false hg,
        by exact_mod_cast hp⟩
  · intro hg
    have hi : (S.slot g).1 = i := by
      have hbundle := (Finset.mem_filter.mp hg).1
      change g ∈ (Finset.univ : Finset (Fin m)).filter
        (fun h => (S.slot h).1 = i) at hbundle
      exact (Finset.mem_filter.mp hbundle).2
    have hp : p g < 0 := by
      have hr := (Finset.mem_filter.mp hg).2
      exact_mod_cast hr
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ g, hi,
      by rw [hS.2.1 g]; simp [spernerPriceSign, not_le_of_gt hp]⟩

end FairDivision.FE
