import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNonempty

/-!
# A globally zero-valued good in the restricted HZ source market

The balancing-good reserve is strictly nonempty for every admissible source
graph. The indexed square market therefore has an actual column that every
buyer values at zero, as required by FE's restricted-source lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- One balancing good gives a zero column in the source utility matrix. -/
theorem exists_marketValueFin_zero_good {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    ∃ g : Fin (s.marketSize G),
      ∀ i : Fin (s.marketSize G), s.marketValueFin G hG i g = 0 := by
  let b : s.MarketGood G :=
    .inr ⟨0, s.balancingGoodsCount_pos G hG⟩
  refine ⟨s.goodEquivFin G hG b, ?_⟩
  intro i
  change ((s.marketUtility G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm ((s.goodEquivFin G hG) b)) : ℚ) : ℝ) = 0
  rw [(s.goodEquivFin G hG).symm_apply_apply]
  exact_mod_cast s.marketUtility_balancing_zero G
    ((s.buyerEquivFin G).symm i)
    ⟨0, s.balancingGoodsCount_pos G hG⟩


/-- Every source-market entry belongs to the unit interval. -/
theorem marketValueFin_unit_interval {n : ℕ}
    (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (i g : Fin (s.marketSize G)) :
    0 ≤ s.marketValueFin G hG i g ∧
      s.marketValueFin G hG i g ≤ 1 := by
  rcases s.marketValueFin_threeValues G hG i g with h | h | h <;>
    rw [h] <;> constructor <;> norm_num

end ThresholdMarketScale
end FairDivision.FE.Hardness
