import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMarketBudgets

/-!
# Numerical low/middle gap charges

The lower-link population has at most 257 buyers, and the floor
population at most 112k. Both low-mass slack charges fit in the Claim 2
comparison tolerance.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem comparisonTolerance_pos (ε : ℝ) (hε : 0 ≤ ε) :
    0 < ((s.referenceTolerance : ℚ) : ℝ) +
      25000 * (s.k : ℝ) * ε := by
  have hk : (0 : ℚ) < s.k := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hr : (0 : ℚ) < s.r := by exact_mod_cast s.r_positive
  have href : (0 : ℚ) < s.referenceTolerance := by
    unfold referenceTolerance
    positivity
  have hrefR : (0 : ℝ) < ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast href
  have hkR : (0 : ℝ) ≤ (s.k : ℝ) := by positivity
  nlinarith [mul_nonneg hkR hε]

/-- The two quantity-slack error terms fit inside `η_cmp`. -/
theorem lowGap_populationBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000) :
    10 * (((s.buyerSetFin G (s.lowerBuyerSet G v)).card : ℝ) * ε) ≤
        ((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε ∧
      16 * (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤
        ((s.referenceTolerance : ℚ) : ℝ) +
          25000 * (s.k : ℝ) * ε := by
  have hcountNat : (s.buyerSetFin G (s.lowerBuyerSet G v)).card ≤ 257 := by
    rw [s.buyerSetFin_card G, s.lowerBuyerSet_card G v]
    unfold lowerLinks
    omega
  have hcount :
      ((s.buyerSetFin G (s.lowerBuyerSet G v)).card : ℝ) ≤ 257 := by
    exact_mod_cast hcountNat
  have hcountErr :
      ((s.buyerSetFin G (s.lowerBuyerSet G v)).card : ℝ) * ε ≤
        257 * ε := mul_le_mul_of_nonneg_right hcount hε
  have hk : (1 : ℝ) ≤ (s.k : ℝ) := by
    exact_mod_cast (show 1 ≤ s.k from
      (by decide : 1 ≤ 28032).trans s.k_lower)
  have hεk : ε ≤ (s.k : ℝ) * ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hε]
  have href : (0 : ℝ) ≤ ((s.referenceTolerance : ℚ) : ℝ) := by
    exact_mod_cast (s.floor_referenceTolerance_window).1
  have hfloor := (s.comparisonTolerance_populationBudgets G hG v
    ε hε hscaled).2.2.2.1
  constructor
  · nlinarith [hcountErr, hεk, href]
  · have hnonneg :
        0 ≤ ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε := by
      positivity
    nlinarith [hfloor]

end ThresholdMarketScale
end FairDivision.FE.Hardness
