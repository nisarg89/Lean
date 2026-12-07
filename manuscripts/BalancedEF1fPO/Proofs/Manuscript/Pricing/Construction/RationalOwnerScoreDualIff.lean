import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreDual

/-!
# Rational owner-score characterization of constrained fPO

The backward direction is the positive-weight tight-dual certificate; the
forward direction is the finite sign-region rationalization theorem. This
logical equivalence is independent of the exact search implementation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A balanced integral allocation for rational values is constrained fPO
exactly when it has rational positive owner-score weights and row potentials. -/
theorem rational_owner_score_dual_iff_fPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A) :
    (∃ α ξ : Fin n → ℚ,
      (∀ i, 0 < α i) ∧
      (∀ i g,
        α i * v i g - ξ i ≤
          α (A g) * v (A g) g - ξ (A g)) ∧
      (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
      (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i)) ↔
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  constructor
  · rintro ⟨α, ξ, hα, hmax, hshort, hlong⟩
    apply constrainedFPO_of_owner_adjusted_score_max
      (fun i g => (v i g : ℝ)) A
      (fun i => (α i : ℝ)) (fun i => (ξ i : ℝ)) hA
    · intro i
      exact_mod_cast hα i
    · intro i g
      exact_mod_cast hmax i g
    · intro i hi
      exact_mod_cast hshort i hi
    · intro i hi
      exact_mod_cast hlong i hi
  · intro hfpo
    exact exists_rational_owner_score_dual_of_fPO hn v A hA hfpo

end FairDivision.FE
