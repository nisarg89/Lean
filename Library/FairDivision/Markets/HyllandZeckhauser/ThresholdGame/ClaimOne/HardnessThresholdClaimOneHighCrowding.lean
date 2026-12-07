import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighSlack

/-!
# High-good crowding at the actual threshold-market scale

This isolates the finite arithmetic contradiction in the high-price floor of
Panageas et al., Lemma 4.20 Claim 1. There are more than one thousand upper
buyers but only thirty-two high goods. If the upper buyers spend at least
90% of their aggregate budgets on approved goods, while their middle and
upper-reference spending is at most one hundred, the high supply cannot
absorb the remainder at a price below `2 r_F` with `r_F ≤ 21/10`.

The restricted-HZ dual/spending argument establishing the two expenditure
premises is still open. This file is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Pure numerical high-group contradiction, with deliberately generous
constants that are uniform in the local outdegree. -/
theorem hzHighCrowding_contradiction
    (C rF pHigh Ehigh Ealt : ℝ)
    (hC : 1000 ≤ C) (hrF : rF ≤ 21 / 10)
    (hp : pHigh ≤ 2 * rF)
    (hbudget : C * (9 / 10) ≤ Ehigh + Ealt)
    (halt : Ealt ≤ 100)
    (hrevenue : Ehigh ≤ 32 * pHigh) : False := by
  nlinarith

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper-buyer population dwarfs the thirty-two high goods. -/
theorem upperBuyerPopulation_ge_thousand
    (hG : G.IsAdmissible) (v : Fin n) :
    1000 ≤ s.upperBuyers (G.outNeighbors v).card := by
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hko : s.k ≤ s.k * (G.outNeighbors v).card := by
    simpa using Nat.mul_le_mul_left s.k ho
  have hko' : 28032 ≤ s.k * (G.outNeighbors v).card :=
    s.k_lower.trans hko
  unfold upperBuyers
  rw [mul_assoc]
  omega

/-- A concrete high-price floor, conditional only on the two named
expenditure estimates and the high-group revenue bound. The preceding
alternative-slack lemma is the entry point for proving `halt`; the global
utility gap and zero-utility expenditure estimate feed `hbudget`. -/
theorem highPrice_ge_floorReference_switch_of_expenditure
    (hG : G.IsAdmissible) (v : Fin n)
    (rF pHigh Δ Ehigh Ealt : ℝ)
    (hrF : rF ≤ 21 / 10) (hΔ : 0 ≤ Δ)
    (hbudget : (s.upperBuyers (G.outNeighbors v).card : ℝ) *
      (9 / 10) ≤ Ehigh + Ealt)
    (halt : pHigh < 2 * rF - Δ → Ealt ≤ 100)
    (hrevenue : Ehigh ≤ (s.highGoods : ℝ) * pHigh) :
    2 * rF - Δ ≤ pHigh := by
  by_contra hnot
  have hp : pHigh < 2 * rF - Δ := lt_of_not_ge hnot
  have hCnat := s.upperBuyerPopulation_ge_thousand G hG v
  have hC : (1000 : ℝ) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ) := by
    exact_mod_cast hCnat
  have hrev' : Ehigh ≤ 32 * pHigh := by
    simpa only [highGoods, Nat.cast_ofNat] using hrevenue
  exact hzHighCrowding_contradiction
    (s.upperBuyers (G.outNeighbors v).card : ℝ)
    rF pHigh Ehigh Ealt hC hrF (by linarith)
    hbudget (halt hp) hrev'

end ThresholdMarketScale
end FairDivision.FE.Hardness
