import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMarketBudgets

/-!
# Reverse middle/high comparison from actual market clearing

Under the Claim 1 high and reference windows and the two common demand
duals, a middle price more than `η_cmp` above half the high price makes
upper and floor buyers spend at most one on middle goods.  Lower-link
budgets then cannot clear the literal middle supply.  The named market
counts and approximation hierarchy discharge every population-error
premise of that contradiction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Half the lower high-price endpoint lies above the middle-revenue
margin `2−1/(2k)`. -/
theorem lowerEndpoint_half_ge_middleRevenueFloor :
    2 - 1 / (2 * (s.k : ℝ)) ≤ ((s.lowerEndpoint : ℚ) : ℝ) / 2 := by
  have hkq : (0 : ℚ) < s.k := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hident : s.lowerEndpoint / 2 =
      2 - 1 / (2 * (s.k : ℚ)) + 1 / (8 * (s.k : ℚ)) := by
    unfold lowerEndpoint
    field_simp [ne_of_gt hkq]
    ring
  have hq : (2 : ℚ) - 1 / (2 * (s.k : ℚ)) ≤
      s.lowerEndpoint / 2 := by
    rw [hident]
    have hnonneg : (0 : ℚ) ≤ 1 / (8 * (s.k : ℚ)) := by positivity
    linarith
  have hcast := (Rat.cast_le (K := ℝ)).2 hq
  simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hcast

/-- The full reverse comparison.  The explicit Claim 1 window and dual
data are already named upstream market outputs; all population numerical
premises are derived here from `kε≤10⁻⁶` and `η_cmp`. -/
theorem middlePrice_le_halfHigh_add_comparisonTolerance
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P m rF eWindow βU μU βF μF : ℝ)
    (hε : 0 ≤ ε)
    (hscaled : (s.k : ℝ) * ε ≤ 1 / 1000000)
    (hPmax : P ≤ 21 / 5)
    (hrFhi : rF ≤ 21 / 10)
    (hPmin : ((s.lowerEndpoint : ℚ) : ℝ) - eWindow ≤ P)
    (hPfloor : 2 * rF - eWindow ≤ P)
    (hWindow : eWindow ≤
      ((s.referenceTolerance : ℚ) : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hμU : μU = 0) (hβF : 1 / 4 ≤ βF)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g = P)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hdualU : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF) :
    m ≤ P / 2 +
      (((s.referenceTolerance : ℚ) : ℝ) +
        25000 * (s.k : ℝ) * ε) := by
  let η : ℝ := ((s.referenceTolerance : ℚ) : ℝ) +
    25000 * (s.k : ℝ) * ε
  have hη : 0 ≤ η := s.comparisonTolerance_nonneg ε hε
  have hbudget := s.comparisonTolerance_populationBudgets G hG v ε hε hscaled
  dsimp only at hbudget
  by_contra hnot
  have hstrict : P / 2 + η < m := lt_of_not_ge hnot
  let Δ : ℝ := m - P / 2
  have hΔpos : 0 < Δ := by dsimp [Δ]; linarith
  have hηΔ : η ≤ Δ := by dsimp [Δ]; linarith
  have he : eWindow ≤ Δ := by dsimp [Δ]; linarith
  have hmargin : 2 - 1 / (2 * (s.k : ℝ)) ≤ m := by
    have hL := s.lowerEndpoint_half_ge_middleRevenueFloor
    dsimp [η] at hstrict
    linarith
  exact s.middleTarget_no_strictGap_of_commonDuals G hG v
    ε P m rF βU μU βF μF Δ eWindow
    hε hPmax hrFhi hPfloor rfl hΔpos he hμU hβF
    x p hHZ hpriceH hpriceM hpriceR hdualU hdualF
    hbudget.1 (hbudget.2.1.trans hηΔ) hbudget.2.2.1
    (hbudget.2.2.2.1.trans hηΔ)
    hmargin hbudget.2.2.2.2.2 hbudget.2.2.2.2.1

end ThresholdMarketScale
end FairDivision.FE.Hardness
