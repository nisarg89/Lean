import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimTwoLowMass
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketScaleIdentities

/-!
# Actual low-supply excess in Claim 2

The specialized threshold market has exactly 64 more low goods at each
vertex than the total number of outgoing wire buyers. This is the
finite-count contradiction used when `q>m/2` makes lower and floor low
purchases negligible.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- Exact supply excess, with no graph-degree assumption. -/
theorem lowGoods_eq_outgoingWireCount_add_sixtyFour
    (s : ThresholdMarketScale) (o : ℕ) :
    s.lowGoods o = s.wireMultiplicity * o + 64 := by
  unfold lowGoods wireMultiplicity
  omega

/-- The inequality form used after conversion to real mass. -/
theorem lowGoods_real_ge_outgoingWireCount_add_sixtyFour
    (s : ThresholdMarketScale) (o : ℕ) :
    ((s.wireMultiplicity * o : ℕ) : ℝ) + 64 ≤
      (s.lowGoods o : ℝ) := by
  exact_mod_cast le_of_eq (s.lowGoods_eq_outgoingWireCount_add_sixtyFour o).symm

end ThresholdMarketScale
end FairDivision.FE.Hardness
