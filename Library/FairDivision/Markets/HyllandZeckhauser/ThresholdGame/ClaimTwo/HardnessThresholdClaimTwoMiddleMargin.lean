import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoMiddleRevenue
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Actual Claim 2 middle-revenue margin

For the specialized `a=1/2` threshold market, twice the middle-good
supply exceeds the upper-buyer count by exactly 64. A price no more than
`1/(2k)` below two still leaves revenue at least ten above the upper
population. This is the actual integer-count ingredient in both Claim 2
middle-price contradictions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Exact count identity underlying the manuscript's middle margin. -/
theorem twice_middleGoods_eq_upperBuyers_add_sixtyFour
    (s : ThresholdMarketScale) (o : ℕ) (ho : 1 ≤ o) :
    2 * s.middleGoods o = s.upperBuyers o + 64 := by
  have hk := s.k_lower
  have hko : 28032 ≤ s.k * o := by
    apply s.k_lower.trans
    simpa using Nat.mul_le_mul_left s.k ho
  unfold middleGoods upperBuyers
  simp only [Nat.mul_assoc]
  omega

/-- In an admissible graph, one middle group has at most `4k` goods. -/
theorem middleGoods_le_fourScale
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (v : Fin n) :
    s.middleGoods (G.outNeighbors v).card ≤ 4 * s.k := by
  have hdeg : (G.outNeighbors v).card ≤ 2 := (hG.2.2 v).2
  have hprod := Nat.mul_le_mul_left (2 * s.k) hdeg
  unfold middleGoods
  omega

/-- Concrete `mS_M≥c_v+10` from the exact market counts. The lower
price premise is the eventual consequence of the high-option slack,
`P≥L−O(Kε)`, and smallness. -/
theorem middleGoods_revenue_ge_upperBuyers_add_ten
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (v : Fin n)
    (m : ℝ)
    (hm : 2 - 1 / (2 * (s.k : ℝ)) ≤ m) :
    (s.upperBuyers (G.outNeighbors v).card : ℝ) + 10 ≤
      m * (s.middleGoods (G.outNeighbors v).card : ℝ) := by
  have ho : 1 ≤ (G.outNeighbors v).card := (hG.2.2 v).1
  have hcount := s.twice_middleGoods_eq_upperBuyers_add_sixtyFour
    (G.outNeighbors v).card ho
  have hupper := s.middleGoods_le_fourScale G hG v
  have hk : (0 : ℝ) < s.k := by exact_mod_cast
    (lt_of_lt_of_le (by decide : 0 < 28032) s.k_lower)
  have hS : 0 ≤ (s.middleGoods (G.outNeighbors v).card : ℝ) := by positivity
  have hcountR :
      2 * (s.middleGoods (G.outNeighbors v).card : ℝ) =
        (s.upperBuyers (G.outNeighbors v).card : ℝ) + 64 := by
    exact_mod_cast hcount
  have hupperR : (s.middleGoods (G.outNeighbors v).card : ℝ) ≤
      4 * (s.k : ℝ) := by exact_mod_cast hupper
  have hfrac :
      (s.middleGoods (G.outNeighbors v).card : ℝ) /
          (2 * (s.k : ℝ)) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hk)).2
    linarith [hupperR]
  have hmul := mul_le_mul_of_nonneg_right hm hS
  rw [sub_mul, one_div_mul_eq_div] at hmul
  linarith [hfrac, hcountR]

end ThresholdMarketScale
end FairDivision.FE.Hardness
