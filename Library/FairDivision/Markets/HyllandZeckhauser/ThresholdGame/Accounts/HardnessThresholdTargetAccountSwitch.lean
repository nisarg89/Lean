import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdRevenueSign

/-!
# The two expenditure switches in Lemma 4.20, Claim 3

The source target account is `Φ = W + (V-c)` up to an accounting error:
`W` is floor spending on target goods, and `V` is upper-buyer spending on
target goods.  The two market-specific reduced-slack estimates are stated
as explicit premises here.  This module isolates the ensuing sign inference
and does not assert those reduced-slack estimates for an HZ equilibrium.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper's spending-switch bounds turn the approximate target account
into the two revenue-sign inequalities required by local decoding. -/
theorem targetAccount_switchBounds
    (κ c ε accountError floorLeak upperDeficit W V Φ z : ℝ)
    (haccount : |Φ - (W + (V - c))| ≤ accountError)
    (hupperBudget : V - c ≤ c * ε)
    (hfloorNonneg : 0 ≤ W)
    (hfloorOff : κ < z → W ≤ floorLeak)
    (hupperOn : z < 1 - κ → c - V ≤ upperDeficit)
    (hpositiveSmall : floorLeak + c * ε + accountError ≤ κ)
    (hnegativeSmall : upperDeficit + accountError ≤ κ) :
    (κ < z → Φ ≤ κ) ∧
      (z < 1 - κ → -κ ≤ Φ) := by
  rcases abs_le.mp haccount with ⟨hlo, hhi⟩
  constructor
  · intro hz
    have hW := hfloorOff hz
    linarith
  · intro hz
    have hV := hupperOn hz
    linarith

/-- Conditional Claim 3 sign decoding once the wire residual estimate and
both reduced-slack expenditure switches have been established. -/
theorem thresholdImplications_of_targetAccount
    (κ δ incoming z Φ c ε accountError floorLeak upperDeficit W V : ℝ)
    (hmargin : 2 * δ < κ)
    (happrox : |Φ / 2 - (incoming - 1 / 2)| ≤ δ)
    (haccount : |Φ - (W + (V - c))| ≤ accountError)
    (hupperBudget : V - c ≤ c * ε)
    (hfloorNonneg : 0 ≤ W)
    (hfloorOff : κ < z → W ≤ floorLeak)
    (hupperOn : z < 1 - κ → c - V ≤ upperDeficit)
    (hpositiveSmall : floorLeak + c * ε + accountError ≤ κ)
    (hnegativeSmall : upperDeficit + accountError ≤ κ) :
    ((1 / 2 : ℝ) + κ < incoming → z ≤ κ) ∧
      (incoming < (1 / 2 : ℝ) - κ → 1 - κ ≤ z) := by
  obtain ⟨hpos, hneg⟩ := targetAccount_switchBounds
    κ c ε accountError floorLeak upperDeficit W V Φ z
    haccount hupperBudget hfloorNonneg hfloorOff hupperOn
    hpositiveSmall hnegativeSmall
  exact thresholdImplications_of_revenueSign κ δ incoming z Φ
    hmargin happrox hpos hneg

end FairDivision.FE.Hardness
