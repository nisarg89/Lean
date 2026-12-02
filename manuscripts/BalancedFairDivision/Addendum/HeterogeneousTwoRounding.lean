import BalancedFairDivision.Addendum.AdmissibleRoundingFlow
import BalancedFairDivision.Addendum.Definitions

set_option autoImplicit false

namespace FairDivision.BF.Addendum

theorem exists_efTwo_of_admissible_score_bounds {n m : ℕ} (hn : 0 < n)
    {overlap : Fin n → Fin m → ℝ} (balancedOverlap : IsBalancedFractional overlap)
    (valuation : Fin n → Finset (Fin m) → ℝ) (score : Fin n → Fin n → ℝ)
    (allowed : Finset (Fin m) → Prop)
    (favorite : ∀ observer position, score observer position ≤ score observer observer)
    (geometry : ∀ A : Allocation n m,
      IsAdmissibleRounding (roundingEpsilon n m) overlap A → IsIntervalConnected 2 A)
    (bracket : ∀ A : Allocation n m,
      IsAdmissibleRounding (roundingEpsilon n m) overlap A → ∀ observer position,
      ∃ lower upper : Finset (Fin m),
        CanDelete 2 lower (bundle A position) ∧ CanDelete 2 upper (bundle A position) ∧
        allowed (bundle A position \ lower) ∧ allowed (bundle A position \ upper) ∧
        valuation observer (bundle A position \ lower) ≤ score observer position ∧
        score observer position ≤ valuation observer (bundle A position \ upper)) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsIntervalConnected 2 A ∧
      IsEFkkWithWitnesses 2 allowed valuation A := by
  obtain ⟨A, admissible, _⟩ := exists_admissible_rounding hn balancedOverlap
  refine ⟨A, admissible.1, geometry A admissible, ?_⟩
  intro observer position
  obtain ⟨_, upper, _, upperDelete, _, upperAllowed, _, upperValue⟩ :=
    bracket A admissible observer observer
  obtain ⟨lower, _, lowerDelete, _, lowerAllowed, _, lowerValue, _⟩ :=
    bracket A admissible observer position
  exact ⟨upper, lower, upperDelete, lowerDelete, upperAllowed, lowerAllowed,
    lowerValue.trans ((favorite observer position).trans upperValue)⟩

end FairDivision.BF.Addendum
