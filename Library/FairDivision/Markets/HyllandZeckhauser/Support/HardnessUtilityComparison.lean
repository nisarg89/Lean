import FairDivision.Markets.Matching.HardnessMatchingBasics

/-!
# Utility bounds for dominated valuations

The expanded market contains class-(ii) agents and interpolation agents
whose original-good values are coordinatewise below another agent's.
Approximate envy-freeness transfers a utility bound from that agent to
the dominated agent with one additional envy error.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Pointwise domination of valuations implies domination of a
nonnegative fractional bundle's value. -/
theorem crossValue_le_of_pointwise {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (i b j : Fin A)
    (hx : IsMatchingFractional x)
    (hdom : ∀ g, w i g ≤ w b g) :
    crossValue w x i j ≤ crossValue w x b j := by
  unfold crossValue
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left (hdom g) (hx.1 j g)

/-- The manuscript's class-(ii) and interpolation endpoint comparison. -/
theorem ownValue_le_dominatingAgent_add_envy {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (i b : Fin A) (hdom : ∀ g, w i g ≤ w b g) :
    crossValue w x i i ≤ crossValue w x b b + e := by
  have hval := crossValue_le_of_pointwise w x i b i hx hdom
  have henvy := hEF b i
  linarith

end FairDivision.FE.Hardness
