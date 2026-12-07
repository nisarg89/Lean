import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedPartition
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperAlternativeExpenditure

/-!
# Claim 1 high-good crowding with both named alternatives

The upper buyer's approved spending is split among high, middle, and
upper-reference goods. The two alternative groups each have an independent
`≤100` estimate. Their combined bound is therefore `≤200`, and the
population-versus-supply contradiction still has a wide margin.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The correct three-group arithmetic contradiction for upper buyers.
The earlier single-`Ealt≤100` interface cannot be obtained by merely adding
two independently proved `≤100` alternative bounds. -/
theorem hzHighCrowding_twoAlternative_contradiction
    (C rF pHigh Ehigh Emiddle Ereference : ℝ)
    (hC : 1000 ≤ C) (hrF : rF ≤ 21 / 10)
    (hp : pHigh ≤ 2 * rF)
    (hbudget : C * (9 / 10) ≤ Ehigh + Emiddle + Ereference)
    (hmiddle : Emiddle ≤ 100) (hreference : Ereference ≤ 100)
    (hrevenue : Ehigh ≤ 32 * pHigh) : False := by
  nlinarith

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper-buyer population forces a high-price floor when its
two named alternative expenditures satisfy their separate bounds. This
keeps the budget and high-revenue premises visible until the restricted-HZ
market accounting is composed. -/
theorem highPrice_ge_floorReference_switch_of_twoAlternatives
    (hG : G.IsAdmissible) (v : Fin n)
    (rF pHigh Δ Ehigh Emiddle Ereference : ℝ)
    (hrF : rF ≤ 21 / 10) (hΔ : 0 ≤ Δ)
    (hbudget : (s.upperBuyers (G.outNeighbors v).card : ℝ) *
      (9 / 10) ≤ Ehigh + Emiddle + Ereference)
    (hmiddle : pHigh < 2 * rF - Δ → Emiddle ≤ 100)
    (hreference : pHigh < 2 * rF - Δ → Ereference ≤ 100)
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
  exact hzHighCrowding_twoAlternative_contradiction
    (s.upperBuyers (G.outNeighbors v).card : ℝ)
    rF pHigh Ehigh Emiddle Ereference hC hrF
    (by linarith) hbudget (hmiddle hp) (hreference hp) hrev'

end ThresholdMarketScale
end FairDivision.FE.Hardness
