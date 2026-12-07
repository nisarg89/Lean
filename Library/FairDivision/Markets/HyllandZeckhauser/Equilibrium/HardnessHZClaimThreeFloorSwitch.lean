import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZOptionSlack
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases

/-!
# Claim 3 floor-buyer expenditure switch

If the decoded high price is above the switch, the floor buyers' low and
middle target options are more expensive than their reference option in
reduced-slack terms.  The manuscript Claim 2 price comparison must supply
the two displayed option-price gaps.  This module proves the resulting
population expenditure estimate with exact constants.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The reference option's feasible dual row converts two price gaps into
one common positive reduced slack for both floor target options. -/
theorem hzFloorTargetSlack_ge_switchGap
    (δ q m r β μ : ℝ)
    (hδ : 0 ≤ δ) (hβ : 1 / 4 ≤ β) (hμ : 0 ≤ μ)
    (href : 0 ≤ hzOptionSlack β μ r 1)
    (hqgap : δ / 8 ≤ q - r / 2)
    (hmgap : δ / 4 ≤ m - r) :
    δ / 32 ≤ hzOptionSlack β μ q (1 / 2) ∧
      δ / 32 ≤ hzOptionSlack β μ m 1 := by
  have hβ0 : 0 ≤ β := by linarith
  have hq0 : 0 ≤ δ / 8 := by positivity
  have hm0 : 0 ≤ δ / 4 := by positivity
  have hlow := hzFloorLowSlack_ge_priceGap
    (1 / 2) q r β μ (by norm_num) (by norm_num) hμ href
  have hqMul := mul_le_mul_of_nonneg_left hqgap hβ0
  have hqBeta := mul_le_mul_of_nonneg_right hβ hq0
  have hmMul := mul_le_mul_of_nonneg_left hmgap hβ0
  have hmBeta := mul_le_mul_of_nonneg_right hβ hm0
  have hmiddle : β * (m - r) ≤ hzOptionSlack β μ m 1 := by
    unfold hzOptionSlack at href ⊢
    linarith
  constructor <;> nlinarith

/-- The floor target good groups together receive only a small expenditure
when the switch price gaps hold.  A later market specialization identifies
`L ∪ M` with the floor target component `W` of the target account. -/
theorem hzFloorTargetExpenditure_mul_switchGap_le
    {A : ℕ} (ε δ P q m r β μ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hβ : 1 / 4 ≤ β)
    (hqgap : δ / 8 ≤ q - r / 2)
    (hmgap : δ / 4 ≤ m - r)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I L M : Finset (Fin A))
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (href : ∀ i ∈ I, 0 ≤ hzOptionSlack β μ r 1)
    (hpriceL : ∀ g ∈ L, p g = q)
    (hpriceM : ∀ g ∈ M, p g = m)
    (hpriceCap : ∀ g ∈ L ∪ M, p g ≤ P)
    (hvalueL : ∀ i ∈ I, ∀ g ∈ L, u i g = 1 / 2)
    (hvalueM : ∀ i ∈ I, ∀ g ∈ M, u i g = 1) :
    (δ / 32) *
        (∑ i ∈ I, ∑ g ∈ L ∪ M, x i g * p g) ≤
      ((2 * ε) * P) * (I.card : ℝ) := by
  classical
  apply hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε (δ / 32) P hε (by positivity) hP u x p hHZ
    I (L ∪ M) β μ hdual ?_ hpriceCap
  intro i hi g hg
  have hslacks := hzFloorTargetSlack_ge_switchGap
    δ q m r β μ hδ hβ (hdual i hi).2.2.1 (href i hi)
      hqgap hmgap
  rcases Finset.mem_union.mp hg with hgL | hgM
  · rw [hpriceL g hgL, hvalueL i hi g hgL]
    simpa only [hzOptionSlack] using hslacks.1
  · rw [hpriceM g hgM, hvalueM i hi g hgM]
    simpa only [hzOptionSlack] using hslacks.2

end FairDivision.FE.Hardness
