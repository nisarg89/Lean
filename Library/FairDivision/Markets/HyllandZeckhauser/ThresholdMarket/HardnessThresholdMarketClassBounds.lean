import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# Numeric supply bounds for the restricted HZ source classes

These are the local integer inequalities behind the FE manuscript's
reference, floor, and high-good class promises. Translating them through
the tagged buyer/good populations is a separate step.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The low and middle goods occupy strictly less than one quarter of
the floor-buyer population. -/
theorem four_targetSupply_lt_floorBuyers
    (s : ThresholdMarketScale) (o : ℕ) (ho : 1 ≤ o) :
    4 * (s.lowGoods o + s.middleGoods o) < s.floorBuyers o := by
  rw [s.floorBuyers_eq_four_supply_add_one o ho]
  omega

/-- The high-good supply is at most half the upper-buyer population. -/
theorem two_highGoods_le_upperBuyers
    (s : ThresholdMarketScale) (o : ℕ) (ho : 1 ≤ o) :
    2 * s.highGoods ≤ s.upperBuyers o := by
  have h := s.upperBuyers_ge_sixtyFour o ho
  unfold highGoods
  omega

/-- The high-good supply is at most half of each wire population. -/
theorem two_highGoods_le_wireMultiplicity
    (s : ThresholdMarketScale) :
    2 * s.highGoods ≤ s.wireMultiplicity := by
  have h := s.wireMultiplicity_ge_sixtyFour
  unfold highGoods
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
