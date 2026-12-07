import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoMiddleRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorTargetValue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorAverageRows

/-!
# Claim 2: floor-buyer middle expenditure under a strict price gap

Floor buyers value their local middle and floor-reference goods equally.
The Claim 1 lower high-price window transports a gap `m-P/2` into a
positive gap `m-r_F`; reference-good dual feasibility then gives selected
middle goods positive reduced slack. The restricted-HZ purchase estimate
bounds their total middle expenditure by one at the explicit population
error scale. No zero-mass-multiplier hypothesis is needed for this row.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The named floor population spends at most one on the middle group in
the branch `m>P/2`. Claim 1 supplies `P≥2r_F−e` and `r_F≤21/10`;
its common floor dual supplies `β≥1/4`. The aggregate-error hypotheses
are the explicit local use of the manuscript's `K²ε` hierarchy. -/
theorem floorBuyer_middleExpenditure_le_one_of_gap
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P m rF β μ Δ e : ℝ)
    (hε : 0 ≤ ε) (hrFhi : rF ≤ 21 / 10)
    (hPwindow : 2 * rF - e ≤ P)
    (hΔ : Δ = m - P / 2) (hΔpos : 0 < Δ)
    (he : e ≤ Δ) (hβ : 1 / 4 ≤ β)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG
      (s.middleGoodSet G v), p g = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hCε : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100)
    (hgap : 200 *
      (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤ Δ) :
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        x i g * p g) ≤ 1 := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let E : ℝ := ∑ i ∈ I, ∑ g ∈ M, x i g * p g
  let t : ℝ := (I.card : ℝ) * ε
  let Γ : ℝ := m - rF
  let σ : ℝ := hzOptionSlack β μ m 1
  have hI : I.Nonempty := s.floorBuyerFin_population_nonempty G hG v
  have hR : (s.goodSetFin G hG
      (s.floorReferenceGoodSet G v)).Nonempty :=
    s.floorBuyerFin_reference_nonempty G hG v
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨gR, hgR⟩ := hR
  have href : 0 ≤ hzOptionSlack β μ rF 1 := by
    have hfeasible := (hdual i₀ hi₀).2.2.2.1 gR
    rw [s.floorBuyerFin_referenceValue G hG v i₀ gR hi₀ hgR,
      hpriceR gR hgR] at hfeasible
    simpa only [hzOptionSlack] using sub_nonneg.mpr hfeasible
  have hΓ : Δ / 2 ≤ Γ := by dsimp [Γ]; linarith
  have hΓpos : 0 < Γ := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hσgap : β * Γ ≤ σ := by
    dsimp [Γ, σ, hzOptionSlack]
    dsimp [hzOptionSlack] at href
    nlinarith
  have hσ0 : 0 ≤ σ := by nlinarith [mul_nonneg hβ0 (le_of_lt hΓpos)]
  have hrF0 : 0 ≤ rF := by
    have hp := hHZ.2.1 gR
    rw [hpriceR gR hgR] at hp
    exact hp
  have hm0 : 0 ≤ m := by dsimp [Γ] at hΓpos; linarith
  have hslack : ∀ i ∈ I, ∀ g ∈ M,
      σ ≤ β * p g + μ - s.marketValueFin G hG i g := by
    intro i hi g hg
    dsimp [σ, hzOptionSlack]
    rw [hpriceM g hg,
      s.floorBuyerFin_middleValue G hG v i g hi hg]
  have hcharge := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε σ m hε hσ0 hm0 (s.marketValueFin G hG) x p hHZ
    I M β μ hdual hslack
    (fun g hg => le_of_eq (hpriceM g hg))
  have hE0 : 0 ≤ E := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro g hg
    exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htsmall : t ≤ 1 / 100 := by simpa only [t, I] using hCε
  have hgap' : 100 * t ≤ Γ := by
    have htgap : 200 * t ≤ Δ := by simpa only [t, I] using hgap
    linarith
  have hmupper : m ≤ 5 / 2 + Γ := by dsimp [Γ]; linarith
  have hcharge' : σ * E ≤ 2 * t * m := by
    dsimp [E, t]
    calc
      σ * (∑ i ∈ I, ∑ g ∈ M, x i g * p g) ≤
          ((2 * ε) * m) * (I.card : ℝ) := hcharge
      _ = 2 * ((I.card : ℝ) * ε) * m := by ring
  exact hzMiddleExpenditure_le_one_of_slack_gap m β σ E Γ t
    (by linarith : 1 / 5 ≤ β) hΓpos hσgap hE0 hmupper
    ht0 htsmall hgap' hcharge'

end ThresholdMarketScale
end FairDivision.FE.Hardness
