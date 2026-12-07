import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetTable
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetFormula

/-!
# Exact lookup equations for the prefix-block market table

The valuation table written by the reduction is the manuscript's role
utility function at the explicit buyer and good offsets. In particular,
all balancing-good columns are zero. These equations are the semantic
postcondition for the eventual costed row-major writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A table cell at the explicit offsets is exactly the tagged role
utility of that buyer and good. -/
theorem marketValueFinOffset_at_roles (hG : G.IsAdmissible)
    (b : s.ListedBuyer G) (g : s.MarketGood G) :
    s.marketValueFinOffset G hG
      ((s.buyerOffsetEquiv G) b)
      ((s.goodOffsetEquiv G hG) g) =
        s.marketUtility G b g := by
  simp [marketValueFinOffset]

/-- Every entry in a balancing-good column is zero. -/
theorem marketValueFinOffset_balancing_zero (hG : G.IsAdmissible)
    (i : Fin (s.marketSize G))
    (j : Fin (s.balancingGoodsCount G)) :
    s.marketValueFinOffset G hG i
      ((s.goodOffsetEquiv G hG) (.inr j)) = 0 := by
  let b := (s.buyerOffsetEquiv G).symm i
  have hi : (s.buyerOffsetEquiv G) b = i := by
    simp [b]
  rw [← hi, s.marketValueFinOffset_at_roles G hG b (.inr j)]
  exact s.marketUtility_balancing_zero G b j

/-- A full row-major valuation stream consists of the literal utility
lookups at the prefix-block indices. -/
theorem marketValueFinOffset_entries (hG : G.IsAdmissible) :
    FairDivision.FE.rationalTableBits (s.marketValueFinOffset G hG) =
      (List.finRange (s.marketSize G)).flatMap fun i =>
        (List.finRange (s.marketSize G)).flatMap fun j =>
          FairDivision.FE.rationalEntryBits
            (s.marketUtility G
              ((s.buyerOffsetEquiv G).symm i)
              ((s.goodOffsetEquiv G hG).symm j)) := by
  rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
