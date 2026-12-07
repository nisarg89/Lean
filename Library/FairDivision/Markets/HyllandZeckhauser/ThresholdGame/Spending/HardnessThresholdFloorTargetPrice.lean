import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorTargetValue

/-!
# Floor-buyer target-price inequalities

The first target-price step of Panageas et al., Lemma 4.20 Claim 1, for the
actual square threshold market. It separates exact demand-dual algebra from
the later population-mass estimates: `hmu` and `hrefSlack` are precisely the
uniform error bounds that those estimates must establish. The conclusions
are division-free, so they remain valid with explicit rational error budgets.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The reference-good dual constraint and an upper cap on the
reference price supply the positive multiplier floor used in the target
comparison. This leaves only the manuscript's small-`μ` estimate and the
already compiled reference-price upper interval as inputs. -/
theorem floorBuyerFin_betaLower_of_referenceCap
    (hG : G.IsAdmissible) (v : Fin n)
    (i gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (p : Fin (s.marketSize G) → ℝ) (r β μ b R Eμ : ℝ)
    (hpR : p gR = r)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hrCap : r ≤ R) (hRpos : 0 < R)
    (hmu : μ ≤ Eμ) (hb : b * R ≤ 1 - Eμ) :
    b ≤ β := by
  obtain ⟨hβ0, _, _, hgoods, _⟩ := hdual
  have href := hgoods gR
  rw [s.floorBuyerFin_referenceValue G hG v i gR hi hgR, hpR] at href
  have hmul : β * r ≤ β * R := mul_le_mul_of_nonneg_left hrCap hβ0
  have hcomp : b * R ≤ β * R := by linarith
  exact le_of_mul_le_mul_right hcomp hRpos

/-- For one actual floor buyer, a positive lower bound on the budget dual
multiplier and an upper bound on reference reduced slack force the own low
and middle prices toward their manuscript target ratios. The missing
population-averaging argument is represented by the explicit bounds on
`μ` and `β*r+μ-1`, not silently assumed as part of restricted HZ. -/
theorem floorBuyerFin_targetPrice_bounds
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (p : Fin (s.marketSize G) → ℝ) (q m r β μ b Eμ ER : ℝ)
    (hpL : p gL = q) (hpM : p gM = m) (hpR : p gR = r)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hb : 0 < b) (hβ : b ≤ β)
    (hEμ : 0 ≤ Eμ) (hER : 0 ≤ ER)
    (hmu : μ ≤ Eμ) (hrefSlack : β * r + μ - 1 ≤ ER) :
    b * (r / 2 - q) ≤ (Eμ + ER) / 2 ∧
      b * (r - m) ≤ ER := by
  obtain ⟨_, _, _, hgoods, _⟩ := hdual
  have hlow := hgoods gL
  have hmiddle := hgoods gM
  rw [s.floorBuyerFin_lowValue G hG v i gL hi hgL, hpL] at hlow
  rw [s.floorBuyerFin_middleValue G hG v i gM hi hgM, hpM] at hmiddle
  have hlowGap : β * (r / 2 - q) ≤ (μ + ER) / 2 := by
    nlinarith [hlow, hrefSlack]
  have hmiddleGap : β * (r - m) ≤ ER := by
    nlinarith [hmiddle, hrefSlack]
  constructor
  · by_cases hgap : 0 ≤ r / 2 - q
    · calc
        b * (r / 2 - q) ≤ β * (r / 2 - q) :=
          mul_le_mul_of_nonneg_right hβ hgap
        _ ≤ (μ + ER) / 2 := hlowGap
        _ ≤ (Eμ + ER) / 2 := by linarith
    · have hnonpos : r / 2 - q ≤ 0 := le_of_lt (lt_of_not_ge hgap)
      have hprod : b * (r / 2 - q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) hnonpos
      linarith
  · by_cases hgap : 0 ≤ r - m
    · exact (mul_le_mul_of_nonneg_right hβ hgap).trans hmiddleGap
    · have hnonpos : r - m ≤ 0 := le_of_lt (lt_of_not_ge hgap)
      have hprod : b * (r - m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) hnonpos
      linarith

/-- Target-price bounds with the multiplier lower bound discharged by
the reference-good dual row and a concrete cap `R` on its price. -/
theorem floorBuyerFin_targetPrice_of_referenceCap
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (p : Fin (s.marketSize G) → ℝ) (q m r β μ b R Eμ ER : ℝ)
    (hpL : p gL = q) (hpM : p gM = m) (hpR : p gR = r)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hb : 0 < b) (hrCap : r ≤ R) (hRpos : 0 < R)
    (hbR : b * R ≤ 1 - Eμ)
    (hEμ : 0 ≤ Eμ) (hER : 0 ≤ ER)
    (hmu : μ ≤ Eμ) (hrefSlack : β * r + μ - 1 ≤ ER) :
    b * (r / 2 - q) ≤ (Eμ + ER) / 2 ∧
      b * (r - m) ≤ ER := by
  have hβ := s.floorBuyerFin_betaLower_of_referenceCap G hG v
    i gR hi hgR p r β μ b R Eμ hpR hdual hrCap hRpos hmu hbR
  exact s.floorBuyerFin_targetPrice_bounds G hG v
    i gL gM gR hi hgL hgM hgR p q m r β μ b Eμ ER
    hpL hpM hpR hdual hb hβ hEμ hER hmu hrefSlack

/-- The same exact market inequality with explicit error coefficients,
matching the `O_a(ε)` shape in Claim 1 once the two population estimates
provide concrete constants `Cμ` and `CR`. -/
theorem floorBuyerFin_targetPrice_errorCoefficients
    (hG : G.IsAdmissible) (v : Fin n)
    (i gL gM gR : Fin (s.marketSize G))
    (hi : i ∈ s.buyerSetFin G (s.floorBuyerSet G v))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (p : Fin (s.marketSize G) → ℝ) (q m r β μ b ε Cμ CR : ℝ)
    (hpL : p gL = q) (hpM : p gM = m) (hpR : p gR = r)
    (hdual : IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hb : 0 < b) (hβ : b ≤ β)
    (hε : 0 ≤ ε) (hCμ : 0 ≤ Cμ) (hCR : 0 ≤ CR)
    (hmu : μ ≤ Cμ * ε)
    (hrefSlack : β * r + μ - 1 ≤ CR * ε) :
    b * (r / 2 - q) ≤ (Cμ + CR) * ε / 2 ∧
      b * (r - m) ≤ CR * ε := by
  have hbase := s.floorBuyerFin_targetPrice_bounds G hG v
    i gL gM gR hi hgL hgM hgR p q m r β μ b
    (Cμ * ε) (CR * ε) hpL hpM hpR hdual hb hβ
    (mul_nonneg hCμ hε) (mul_nonneg hCR hε) hmu hrefSlack
  rcases hbase with ⟨hlow, hmiddle⟩
  constructor
  · calc
      b * (r / 2 - q) ≤ (Cμ * ε + CR * ε) / 2 := hlow
      _ = (Cμ + CR) * ε / 2 := by ring
  · exact hmiddle

end ThresholdMarketScale
end FairDivision.FE.Hardness
