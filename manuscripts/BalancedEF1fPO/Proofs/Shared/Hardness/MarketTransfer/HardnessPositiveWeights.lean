import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualNormalized

/-!
# Positivity of welfare weights after spending normalization

Once the expanded market forces every agent's spending close to one, the
common-improvement dual's slack identity and utility upper bound force
all welfare weights to be positive. This is the final algebraic step of
the spending-synchronization paragraph in the manuscript.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Near-unit spending, a small slack, and utility at most one force a
quantitative lower bound on an agent's dual welfare weight. -/
theorem weight_ge_of_spending_lower {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (α ξ p s : Fin A → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (ρ σ : ℝ) (i : Fin A)
    (hU : crossValue w x i i ≤ 1)
    (hb : 1 - ρ ≤ matchingSpending p x i)
    (hs : s i ≤ σ) :
    1 - ρ - σ ≤ α i := by
  have hslack := hsupport.2 i
  have hξi := hξ i
  have hprod : α i * crossValue w x i i ≤ α i := by
    nlinarith [mul_nonneg (hα i) (sub_nonneg.mpr hU)]
  linarith

/-- The strict version used to divide by each welfare weight when
recovering a restricted HZ equilibrium. -/
theorem weight_pos_of_spending_lower {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (α ξ p s : Fin A → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (ρ σ : ℝ) (hsmall : ρ + σ < 1)
    (i : Fin A) (hU : crossValue w x i i ≤ 1)
    (hb : 1 - ρ ≤ matchingSpending p x i)
    (hs : s i ≤ σ) :
    0 < α i := by
  have h := weight_ge_of_spending_lower w x α ξ p s hα hξ
    hsupport ρ σ i hU hb hs
  linarith

end FairDivision.FE.Hardness
