import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageError

/-!
# Explicit floor-target error coefficients under a short reference window

This is a rational-constant instance of the Claim 1 average.
The reference window and error cap are visible hypotheses; a later theorem
must derive the window from the already compiled reference-price inequalities
and the paper's `K, τ, ε` parameter choice.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A fixed rational reference interval around the manuscript's nominal
floor price, together with a small error, implies the two average-mass
margins used above. -/
theorem floorAverage_margins_of_referenceWindow
    (ε r : ℝ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hrlo : (19 / 10 : ℝ) ≤ r)
    (hrhi : r ≤ (21 / 10 : ℝ)) :
    r * ((1 / 8 : ℝ) + ε + 1 / 4) ≤ 1 ∧
      r * ((1 / 6 : ℝ) + 1 / 4) + 1 + ε ≤ r := by
  have hrnonneg : 0 ≤ r := by linarith
  have hεproduct := mul_le_mul_of_nonneg_left hεsmall hrnonneg
  constructor <;> nlinarith [hεproduct]

/-- With the named population average and the explicit `12ε,16ε` dual
errors, the two floor target prices satisfy concrete Claim 1 inequalities.
These constants are deliberately conservative; the manuscript writes
`O_a(ε)` and does not require their exact values. -/
theorem floorBuyerFin_targetPrice_of_referenceWindow
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε r q m β μ : ℝ) (hε : 0 ≤ ε)
    (hεsmall : ε ≤ 1 / 100)
    (hrlo : (19 / 10 : ℝ) ≤ r)
    (hrhi : r ≤ (21 / 10 : ℝ))
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (hpL : p gL = q) (hpM : p gM = m)
    (hdual : ∀ j ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG j) p β μ) :
    r / 2 - 56 * ε ≤ q ∧ r - 64 * ε ≤ m := by
  have hmargins := floorAverage_margins_of_referenceWindow
    ε r hε hεsmall hrlo hrhi
  have hrone : 1 < r := by linarith
  obtain ⟨_, _, hmu, hrefSlack⟩ :=
    s.floorBuyerFin_averageDualErrors G hG v ε r hε hrone
      x p hHZ hpriceR β μ hdual hmargins.1 hmargins.2
  have hEμ : 0 ≤ 12 * ε := by nlinarith
  have hER : 0 ≤ 16 * ε := by nlinarith
  have hbR : (1 / 4 : ℝ) * (21 / 10) ≤ 1 - 12 * ε := by
    nlinarith [hεsmall]
  have htarget := s.floorBuyerFin_targetPrice_of_referenceCap G hG v
    i gL gM gR hi hgL hgM hgR p q m r β μ
    (1 / 4) (21 / 10) (12 * ε) (16 * ε)
    hpL hpM (hpriceR gR hgR) (hdual i hi)
    (by norm_num) hrhi (by norm_num) hbR hEμ hER hmu hrefSlack
  constructor <;> nlinarith [htarget.1, htarget.2]

/-- Claim 1's low and middle floor prices from the actual restricted-HZ
answer, under an explicit reference window and small equilibrium error.
The common optimal demand dual is now constructed from the named floor
rows and the zero-price balancing good. -/
theorem floorBuyerFin_targetPrice_of_restrictedHZ_window
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε r q m : ℝ) (hε : 0 ≤ ε)
    (hεsmall : ε ≤ 1 / 100)
    (hrlo : (19 / 10 : ℝ) ≤ r)
    (hrhi : r ≤ (21 / 10 : ℝ))
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = r)
    (hpL : p gL = q) (hpM : p gM = m) :
    r / 2 - 56 * ε ≤ q ∧ r - 64 * ε ≤ m := by
  obtain ⟨β, μ, hdual⟩ :=
    s.exists_floorBuyerFin_commonDemandDual G hG v ε x p hHZ
  exact s.floorBuyerFin_targetPrice_of_referenceWindow G hG v
    i gL gM gR hi hgL hgM hgR ε r q m β μ hε hεsmall
    hrlo hrhi x p hHZ hpriceR hpL hpM hdual

end ThresholdMarketScale
end FairDivision.FE.Hardness
