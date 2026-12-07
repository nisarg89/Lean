import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic

/-!
# Final sign step in quantitative local threshold decoding

Source Lemma 4.20 Claim 3 ends by comparing a target-revenue residual with
twice the incoming decoded-sum displacement. The difficult market analysis
must supply the residual approximation and the two switch/expenditure
inequalities. This module only records the final real-arithmetic inference.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A revenue residual within `δ` of twice the incoming threshold
displacement yields both threshold implications, provided price-switch
arguments prohibit a residual of the wrong sign at an interior decoded
price. The latter two hypotheses are exactly the unfinished market-specific
parts of Claim 3. -/
theorem thresholdImplications_of_revenueSign
    (κ δ incoming z Φ : ℝ)
    (hmargin : 2 * δ < κ)
    (happrox : |Φ / 2 - (incoming - 1 / 2)| ≤ δ)
    (hpositiveSwitch : κ < z → Φ ≤ κ)
    (hnegativeSwitch : z < 1 - κ → -κ ≤ Φ) :
    ((1 / 2 : ℝ) + κ < incoming → z ≤ κ) ∧
      (incoming < (1 / 2 : ℝ) - κ → 1 - κ ≤ z) := by
  rcases abs_le.mp happrox with ⟨hlo, hhi⟩
  constructor
  · intro hin
    by_contra hnot
    have hz : κ < z := lt_of_not_ge hnot
    have hΦ := hpositiveSwitch hz
    linarith
  · intro hin
    by_contra hnot
    have hz : z < 1 - κ := lt_of_not_ge hnot
    have hΦ := hnegativeSwitch hz
    linarith

end FairDivision.FE.Hardness
