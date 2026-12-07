import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZFloorLowExpenditure
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases

/-!
# Floor-buyer low expenditure from a common demand dual

This is the quantitative Claim 1 purchase estimate. The low price is not
bounded above: its own reduced slack controls expenditure in that regime.
The market-row specialization is kept in a separate module.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A population sharing the same optimal demand multipliers spends at most
one unit on a half-value low group above the floor switch. -/
theorem hzFloorPopulation_lowExpenditure_le_one {A : ℕ}
    (ε q r β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (hr : r ≤ 21 / 10)
    (hβ : 1 / 4 ≤ β) (hμ : 0 ≤ μ) (hΔ : 0 < Δ)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (hI : I.Nonempty) (gR : Fin A)
    (hCεΔ : (I.card : ℝ) * ε ≤ Δ / 32)
    (hCε : (I.card : ℝ) * ε ≤ 1 / 16)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hreference : p gR = r)
    (hreferenceValue : ∀ i ∈ I, u i gR = 1)
    (hprice : ∀ g ∈ S, p g = q)
    (hvalue : ∀ i ∈ I, ∀ g ∈ S, u i g = 1 / 2)
    (hswitch : r / 2 + Δ ≤ q) :
    (∑ i ∈ I, ∑ g ∈ S, x i g * p g) ≤ 1 := by
  classical
  let σ := hzOptionSlack β μ q (1 / 2)
  let E := ∑ i ∈ I, ∑ g ∈ S, x i g * p g
  obtain ⟨i, hi⟩ := hI
  have href : 0 ≤ hzOptionSlack β μ r 1 := by
    have hf := (hdual i hi).2.2.2.1 gR
    rw [hreference, hreferenceValue i hi] at hf
    simpa only [hzOptionSlack] using sub_nonneg.mpr hf
  have hslopes := hzFloorLowSlack_twoRegime q r β μ Δ
    (by linarith) hμ hswitch href
  have hσ : 0 ≤ σ := by
    dsimp [σ]
    nlinarith [hslopes.1, mul_nonneg
      (show 0 ≤ β by linarith) (le_of_lt hΔ)]
  have hE : 0 ≤ E := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro g _
    exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
  have hselected : ∀ i ∈ I, ∀ g ∈ S,
      σ ≤ β * p g + μ - u i g := by
    intro i hi g hg
    rw [hprice g hg, hvalue i hi g hg]
    rfl
  have hraw := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε σ q hε hσ hq u x p hHZ I S β μ hdual hselected
      (fun g hg => le_of_eq (hprice g hg))
  have hcharge : σ * E ≤ (2 * ε * (I.card : ℝ)) * q := by
    dsimp [E] at hraw ⊢
    nlinarith [hraw]
  exact hzFloorUnboundedLowExpenditure_le_one
    ε (I.card : ℝ) q r β Δ σ E hε (by positivity) hq hE
    hr hβ hΔ hCεΔ hCε hslopes.1 hslopes.2 hcharge

end FairDivision.FE.Hardness
