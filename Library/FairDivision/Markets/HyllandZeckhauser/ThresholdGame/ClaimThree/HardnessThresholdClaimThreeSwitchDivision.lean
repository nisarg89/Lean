import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdTargetAccountSwitch

/-!
# Dividing the Claim 3 reduced-slack spending estimates

The market switch lemmas yield multiplicative payment inequalities with a
positive price gap. This file turns those inequalities into the additive
floor-leak and upper-deficit bounds consumed by the target account. It
does not assume an unproved market-price comparison silently.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The floor reduced-slack estimate gives an explicit leakage bound. -/
theorem floorPayment_le_of_switchGap
    (δ ε P F W : ℝ) (hδ : 0 < δ)
    (hswitch : (δ / 32) * W ≤ (2 * ε) * P * F) :
    W ≤ (64 * ε * P * F) / δ := by
  have hmul : W * δ ≤ 64 * ε * P * F := by
    nlinarith [hswitch]
  exact (le_div_iff₀ hδ).2 hmul

/-- The upper half-value alternative spending has the corresponding
explicit reduced-slack bound. -/
theorem upperAlternativePayment_le_of_switchGap
    (δ ε N A : ℝ) (hδ : 0 < δ)
    (hswitch : (δ / 20) * A ≤ (6 * ε) * N) :
    A ≤ (120 * ε * N) / δ := by
  have hmul : A * δ ≤ 120 * ε * N := by
    nlinarith [hswitch]
  exact (le_div_iff₀ hδ).2 hmul

/-- Once approved spending is partitioned into target payment and the
half-value alternatives, the upper reduced-slack estimate bounds the
target-account deficit. -/
theorem upperTargetDeficit_le_of_switchGap
    (c V A δ ε N : ℝ) (hδ : 0 < δ)
    (happroved : c * (1 - 5 * ε) ≤ V + A)
    (hswitch : (δ / 20) * A ≤ (6 * ε) * N) :
    c - V ≤ 5 * c * ε + (120 * ε * N) / δ := by
  have hA := upperAlternativePayment_le_of_switchGap
    δ ε N A hδ hswitch
  nlinarith [happroved]

/-- The exact abstract Claim 3 account, now requiring only the two
market-specific multiplicative switch estimates and its explicit
smallness inequalities. -/
theorem targetAccount_switchBounds_of_multiplicative
    (κ c ε δ accountError P F N W V A Φ z : ℝ)
    (hδ : 0 < δ)
    (haccount : |Φ - (W + (V - c))| ≤ accountError)
    (hupperBudget : V - c ≤ c * ε)
    (hfloorNonneg : 0 ≤ W)
    (happroved : c * (1 - 5 * ε) ≤ V + A)
    (hfloorMul : κ < z → (δ / 32) * W ≤ (2 * ε) * P * F)
    (hupperMul : z < 1 - κ → (δ / 20) * A ≤ (6 * ε) * N)
    (hpositiveSmall :
      (64 * ε * P * F) / δ + c * ε + accountError ≤ κ)
    (hnegativeSmall :
      5 * c * ε + (120 * ε * N) / δ + accountError ≤ κ) :
    (κ < z → Φ ≤ κ) ∧
      (z < 1 - κ → -κ ≤ Φ) := by
  apply targetAccount_switchBounds
    κ c ε accountError ((64 * ε * P * F) / δ)
      (5 * c * ε + (120 * ε * N) / δ) W V Φ z
    haccount hupperBudget hfloorNonneg
  · intro hz
    exact floorPayment_le_of_switchGap δ ε P F W hδ (hfloorMul hz)
  · intro hz
    exact upperTargetDeficit_le_of_switchGap
      c V A δ ε N hδ happroved (hupperMul hz)
  · exact hpositiveSmall
  · exact hnegativeSmall

end FairDivision.FE.Hardness
