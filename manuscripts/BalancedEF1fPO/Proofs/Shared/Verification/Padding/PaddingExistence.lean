import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingEfficiency
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.PaddingFairness
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.PureSigns

/-!
# Unconstrained existence by zero-dummy padding

The mathematical existence consequence after Section 3 of the FE manuscript.
The padding uses `m*(n-1)` universally zero-valued items, obtains a balanced
allocation from the main theorem, and deletes the dummies. Fairness and
fractional efficiency project through separate compiled transport lemmas.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every additive mixed-manna instance has an EF[1,1] allocation that is
fractionally Pareto optimal among all complete fractional allocations. -/
theorem exists_ef11_unconstrainedFPO :
    ∀ (n m : ℕ), 0 < n → ∀ v : Fin n → Fin m → ℝ,
      ∃ A : Allocation n m,
        IsEF11 (additiveAsBundleValue v) A ∧ IsUnconstrainedFPO v A := by
  intro n m hn v
  by_cases hone : n = 1
  · subst n
    obtain ⟨A, _, hef, _, _⟩ := exists_balanced_ef11_fpo 1 m (by omega) v
    refine ⟨A, hef, ?_⟩
    intro x hx himprovement
    obtain ⟨_, i, hi⟩ := himprovement
    have hxi (g : Fin m) : x i g = 1 := by
      have hcol := hx.2 g
      simpa [Fin.sum_univ_one, Subsingleton.elim i 0] using hcol
    have hval : fractionalValue v x i = additiveValue v i (bundle A i) := by
      simp [fractionalValue, additiveValue, bundle_one, hxi]
    exact (lt_irrefl _) (hval ▸ hi)
  by_cases hm : m = 0
  · subst m
    obtain ⟨A, _, hef, _, _⟩ := exists_balanced_ef11_fpo n 0 hn v
    refine ⟨A, hef, ?_⟩
    intro x _ himprovement
    obtain ⟨_, i, hi⟩ := himprovement
    simp [additiveValue, fractionalValue] at hi
  have hn2 : 1 < n := by omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨B, _, hef, hfpo, _⟩ :=
    exists_balanced_ef11_fpo n (m + dummyCount n m) hn (paddedValue v)
  exact ⟨projectPaddedAllocation B,
    ef11_projectPaddedAllocation v B hef,
    constrainedFPO_projectPaddedAllocation hn2 hm0 v B hfpo⟩

/-- In goods instances, the unconstrained padding consequence yields EF1. -/
theorem exists_ef1_unconstrainedFPO_goods :
    ∀ (n m : ℕ), 0 < n → ∀ v : Fin n → Fin m → ℝ,
      (∀ i g, 0 ≤ v i g) →
      ∃ A : Allocation n m, IsEF1 v A ∧ IsUnconstrainedFPO v A := by
  intro n m hn v hval
  obtain ⟨A, hef, hfpo⟩ := exists_ef11_unconstrainedFPO n m hn v
  exact ⟨A, ef1_of_ef11_goods v hval A hef, hfpo⟩

/-- In chores instances, the unconstrained padding consequence yields EF1. -/
theorem exists_ef1_unconstrainedFPO_chores :
    ∀ (n m : ℕ), 0 < n → ∀ v : Fin n → Fin m → ℝ,
      (∀ i g, v i g ≤ 0) →
      ∃ A : Allocation n m, IsEF1 v A ∧ IsUnconstrainedFPO v A := by
  intro n m hn v hval
  obtain ⟨A, hef, hfpo⟩ := exists_ef11_unconstrainedFPO n m hn v
  exact ⟨A, ef1_of_ef11_chores v hval A hef, hfpo⟩

end FairDivision.FE
