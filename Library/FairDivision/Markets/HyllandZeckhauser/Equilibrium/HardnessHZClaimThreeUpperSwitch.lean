import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperBudgetError
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZOptionSlack
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases

/-!
# Claim 3 upper-buyer expenditure switch

A low encoded target price leaves both half-value alternatives with positive
reduced slack.  The sharp `1-5ε` approved-spending estimate then forces
nearly the entire upper-buyer budget onto the target high group.  The
price gaps and compact alternative-price cap are exposed as the precise
remaining Claim 2 inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A half-value option priced above half the target high price by
`δ/4` has reduced slack at least `δ/20` when `β≥1/5`. -/
theorem hzUpperHalfOptionSlack_ge_switchGap
    (δ P Q β μ : ℝ)
    (hδ : 0 ≤ δ) (hβ : 1 / 5 ≤ β) (hμ : μ = 0)
    (hhigh : 0 ≤ hzOptionSlack β μ P 1)
    (hgap : P / 2 + δ / 4 ≤ Q) :
    δ / 20 ≤ hzOptionSlack β μ Q (1 / 2) := by
  have hβ0 : 0 ≤ β := by linarith
  have hgap' : δ / 4 ≤ Q - P / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap' hβ0
  have hβδ := mul_le_mul_of_nonneg_right hβ
    (by positivity : 0 ≤ δ / 4)
  rw [hzUpperMiddleSlack_identity (1 / 2) Q P β μ]
  nlinarith [hmul, hβδ, hhigh]

/-- A common upper-buyer dual bounds expenditure on any union of
half-value alternatives satisfying the low-target switch gap. -/
theorem hzUpperAlternativeExpenditure_mul_switchGap_le
    {A : ℕ} (ε δ P : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hβ : 1 / 5 ≤ β) (hμ : μ = 0)
    (hhigh : ∀ i ∈ I, 0 ≤ hzOptionSlack β μ P 1)
    (hpriceGap : ∀ g ∈ S, P / 2 + δ / 4 ≤ p g)
    (hpriceCap : ∀ g ∈ S, p g ≤ 3)
    (hvalue : ∀ i ∈ I, ∀ g ∈ S, u i g = 1 / 2) :
    (δ / 20) *
        (∑ i ∈ I, ∑ g ∈ S, x i g * p g) ≤
      (6 * ε) * (I.card : ℝ) := by
  classical
  have hslack : ∀ i ∈ I, ∀ g ∈ S,
      δ / 20 ≤ β * p g + μ - u i g := by
    intro i hi g hg
    rw [hvalue i hi g hg]
    simpa only [hzOptionSlack] using
      (hzUpperHalfOptionSlack_ge_switchGap
        δ P (p g) β μ hδ hβ hμ (hhigh i hi) (hpriceGap g hg))
  have hraw := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε (δ / 20) 3 hε (by positivity) (by norm_num)
    u x p hHZ I S β μ hdual hslack hpriceCap
  nlinarith [hraw]

/-- The exact arithmetic switch from nearly full approved spending and
small alternative spending to nearly full target spending.  This is the
upper-buyer `V` premise in `targetAccount_switchBounds`. -/
theorem hzUpperTargetExpenditure_switch
    (δ ε C approved target alternative deficit : ℝ)
    (hδ : 0 < δ)
    (hpart : approved = target + alternative)
    (hbudget : C * (1 - 5 * ε) ≤ approved)
    (halt : (δ / 20) * alternative ≤ (6 * ε) * C)
    (hsmall : (δ / 20) * (5 * ε * C) +
      (6 * ε) * C ≤ (δ / 20) * deficit) :
    C - target ≤ deficit := by
  have hgap : C - target ≤ 5 * ε * C + alternative := by
    nlinarith [hpart, hbudget]
  have hmul := mul_le_mul_of_nonneg_left hgap
    (by linarith : 0 ≤ δ / 20)
  nlinarith [hmul, halt, hsmall]

end FairDivision.FE.Hardness
