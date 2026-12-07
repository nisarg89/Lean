import BalancedEF1fPO.Proofs.Shared.Verification.Padding.PaddingExistence

/-! Real-valued existence statements in the main manuscript. An allocation assigns
each item to one agent. Constrained fPO uses all balanced fractional competitors,
and unconstrained fPO allows all complete fractional competitors. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Main

/-- Theorem 1. All guarantees refer to the same allocation. -/
theorem balanced_existence (n m : ℕ) (hn : 0 < n) (v : Fin n → Fin m → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsEF11 (additiveAsBundleValue v) A ∧
      IsConstrainedFPO v A ∧ (n ∣ m → IsSwapEF v A) := by
  exact exists_balanced_ef11_fpo n m hn v

/-- Corollary 1. Zero values are allowed for either sign. -/
theorem pure_sign_existence (n m : ℕ) (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (hsign : (∀ i g, 0 ≤ v i g) ∨ (∀ i g, v i g ≤ 0)) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsEF1 v A ∧ IsConstrainedFPO v A := by
  rcases hsign with h | h
  · obtain ⟨A, hbal, hef, hfpo, _⟩ := exists_balanced_ef1_fpo_goods n m hn v h
    exact ⟨A, hbal, hef, hfpo⟩
  · obtain ⟨A, hbal, hef, hfpo, _⟩ := exists_balanced_ef1_fpo_chores n m hn v h
    exact ⟨A, hbal, hef, hfpo⟩

/-- Corollary 2. Both the signed and pure-sign conclusions use unconstrained fPO. -/
theorem unconstrained_existence (n m : ℕ) (hn : 0 < n) (v : Fin n → Fin m → ℝ) :
    (∃ A : Allocation n m, IsEF11 (additiveAsBundleValue v) A ∧ IsUnconstrainedFPO v A) ∧
    (((∀ i g, 0 ≤ v i g) ∨ (∀ i g, v i g ≤ 0)) →
      ∃ A : Allocation n m, IsEF1 v A ∧ IsUnconstrainedFPO v A) := by
  refine ⟨exists_ef11_unconstrainedFPO n m hn v, ?_⟩
  rintro (h | h)
  · exact exists_ef1_unconstrainedFPO_goods n m hn v h
  · exact exists_ef1_unconstrainedFPO_chores n m hn v h

end FairDivision.FE.MixedManna.Main
