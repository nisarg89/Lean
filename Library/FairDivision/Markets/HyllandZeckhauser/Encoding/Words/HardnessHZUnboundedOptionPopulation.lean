import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUnboundedOptionExpenditure

/-!
# Population expenditure on an unbounded-price half-value option

A fixed cap on an alternative group's price is unavailable in Claim 1.
The option's own price raises its reduced slack, so the expenditure charge
remains bounded. This lemma connects the compiled HZ population charge to
the two-regime numerical bound. Market row specialization follows separately.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Once the global utility-gap argument makes the upper buyer's
mass-dual multiplier zero, a high option priced at most `21/5` forces a
uniform positive budget-dual multiplier. -/
theorem hzUpperBeta_ge_fifth_of_zeroMassMultiplier
    (pHigh β : ℝ) (hpHigh : pHigh ≤ 21 / 5)
    (hβ : 0 ≤ β)
    (hhigh : 0 ≤ hzOptionSlack β 0 pHigh 1) :
    1 / 5 ≤ β := by
  have hnonneg : 0 ≤ (5 - pHigh) * β :=
    mul_nonneg (by linarith) hβ
  unfold hzOptionSlack at hhigh
  nlinarith

/-- A common-dual population spends at most one hundred on an alternative
half-value group, regardless of its price. The explicit `C epsilon`
assumptions are the local quantitative part of the manuscript's
`K² epsilon` hierarchy. -/
theorem hzHalfValuePopulation_expenditure_le_hundred {A : ℕ}
    (ε P pHigh β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hP : 0 ≤ P) (hμ : 0 ≤ μ)
    (hpHigh : pHigh ≤ 21 / 5) (hβ : 1 / 5 ≤ β)
    (hΔ : 0 < Δ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A))
    (hCε : (I.card : ℝ) * ε ≤ 1)
    (hCεΔ : (I.card : ℝ) * ε ≤ Δ / 4)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hprice : ∀ g ∈ S, p g = P)
    (hvalue : ∀ i ∈ I, ∀ g ∈ S, u i g = 1 / 2)
    (hhighSlack : 0 ≤ hzOptionSlack β μ pHigh 1)
    (hgap : β * (Δ / 4) ≤ hzOptionSlack β μ P (1 / 2)) :
    (∑ i ∈ I, ∑ g ∈ S, x i g * p g) ≤ 100 := by
  classical
  let σ := hzOptionSlack β μ P (1 / 2)
  let E := ∑ i ∈ I, ∑ g ∈ S, x i g * p g
  have hσ : 0 ≤ σ := by
    have hβ0 : 0 ≤ β := by linarith
    nlinarith [hgap, mul_nonneg hβ0 (le_of_lt hΔ)]
  have hE : 0 ≤ E := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro g _
    exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
  have hslope : β * (P - pHigh / 2) ≤ σ := by
    have hid := hzUpperMiddleSlack_identity (1 / 2) P pHigh β μ
    dsimp [σ]
    rw [hid]
    nlinarith [hμ, hhighSlack]
  have hslack : ∀ i ∈ I, ∀ g ∈ S,
      σ ≤ β * p g + μ - u i g := by
    intro i hi g hg
    rw [hprice g hg, hvalue i hi g hg]
    rfl
  have hspend := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε σ P hε hσ hP u x p hHZ I S β μ hdual hslack
    (fun g hg => le_of_eq (hprice g hg))
  have hspend' : σ * E ≤ (2 * ε * (I.card : ℝ)) * P := by
    dsimp [E] at hspend ⊢
    nlinarith [hspend]
  exact hzUnboundedOptionExpenditure_le_hundred
    ε (I.card : ℝ) P pHigh β Δ σ E
    hε (by positivity) hP hE hpHigh hβ hΔ hCε hCεΔ
    hgap hslope hspend'

end FairDivision.FE.Hardness
