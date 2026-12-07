import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowMassClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerNearBudget
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoLowMass

/-!
# Lower-link low quantity above half the middle price

A lower-link buyer values low goods at one half and middle goods at one.
When the low price exceeds half the middle price, middle-good dual
feasibility makes low goods strictly suboptimal. The population slack
charge then limits the whole lower-link population to one low unit at
the explicit `10 C ε ≤ Δ` scale.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Named lower links consume at most one low unit when
`q≥m/2+Δ` and the gap absorbs their HZ approximation error. -/
theorem lowerBuyerFin_lowMass_le_one_of_middleGap
    (hG : G.IsAdmissible) (v : Fin n)
    (gM : Fin (s.marketSize G))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε q m β μ Δ : ℝ)
    (hε : 0 ≤ ε) (hβ : 1 / 5 ≤ β)
    (hΔ : 0 < Δ) (hgap : m / 2 + Δ ≤ q)
    (hsmall : 10 *
      (((s.buyerSetFin G (s.lowerBuyerSet G v)).card : ℝ) * ε) ≤ Δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : p gM = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) ≤ 1 := by
  classical
  let I := s.buyerSetFin G (s.lowerBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let σ : ℝ := hzOptionSlack β μ q (1 / 2)
  let t : ℝ := (I.card : ℝ) * ε
  let mass : ℝ := ∑ i ∈ I, bundleMass x L i
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [I]
    rw [s.buyerSetFin_card G, s.lowerBuyerSet_card G v]
    have hpop := s.lowerLinks_ge_twoHundredFiftyOne
      (G.inNeighbors v).card (hG.2.1 v)
    omega
  obtain ⟨i₀, hi₀⟩ := hI
  have hμ : 0 ≤ μ := (hdual i₀ hi₀).2.2.1
  have hmiddle : 0 ≤ hzOptionSlack β μ m 1 := by
    have hfeasible := (hdual i₀ hi₀).2.2.2.1 gM
    have hv : s.marketValueFin G hG i₀ gM = 1 := by
      rw [s.lowerBuyerFin_value_eq_twoGroups G hG v i₀ gM hi₀]
      have hnotL : gM ∉ L := by
        intro hgL
        exact (Finset.disjoint_left.mp
          (s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v)) hgL hgM
      simp [L, hnotL, hgM]
    rw [hv, hpriceM] at hfeasible
    simpa only [hzOptionSlack] using sub_nonneg.mpr hfeasible
  have hlow := hzLowerLowSlack_ge_priceGap q m β μ hμ hmiddle
  have hβ0 : 0 ≤ β := by linarith
  have hσgap : β * Δ ≤ σ := by
    dsimp [σ]
    have hmul := mul_le_mul_of_nonneg_left
      (show Δ ≤ q - m / 2 by linarith) hβ0
    linarith
  have hσ0 : 0 ≤ σ := by
    have hprod := mul_nonneg hβ0 (le_of_lt hΔ)
    linarith
  have hslack : ∀ i ∈ I, ∀ g ∈ L,
      σ ≤ β * p g + μ - s.marketValueFin G hG i g := by
    intro i hi g hg
    dsimp [σ, hzOptionSlack]
    rw [hpriceL g (by simpa only [L] using hg),
      s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi]
    simp [L, hg]
  have hcharge : σ * mass ≤ 2 * t := by
    have hraw := hzPopulationMass_mul_slack_le_twoError
      ε σ hε (s.marketValueFin G hG) x p hHZ
      I L β μ hdual hslack
    dsimp only [mass, t]
    calc
      σ * (∑ i ∈ I, bundleMass x L i) ≤
          (2 * ε) * (I.card : ℝ) := hraw
      _ = 2 * ((I.card : ℝ) * ε) := by ring
  have hmass : 0 ≤ mass := by
    dsimp [mass, bundleMass]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro g _
    exact hHZ.1.1 i g
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsmall' : 10 * t ≤ Δ := by simpa only [t, I] using hsmall
  exact hzLowMass_le_one_of_slack_charge β σ mass Δ t
    hβ hΔ hσgap hmass ht hsmall' hcharge

end ThresholdMarketScale
end FairDivision.FE.Hardness
