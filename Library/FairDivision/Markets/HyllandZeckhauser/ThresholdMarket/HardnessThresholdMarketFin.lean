import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketUtility
import Mathlib.Data.Fintype.EquivFin

/-!
# Square finite-index presentation of the restricted HZ source market

The noncomputable equivalences serve the mathematical existence reduction.
A PPAD reduction must replace them with a costed, explicit group-offset
serialization. No machine-time claim is made here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Number of buyers and, after balancing, goods in the market. -/
abbrev marketSize : ℕ := s.totalListedBuyers G

noncomputable def buyerEquivFin :
    s.ListedBuyer G ≃ Fin (s.marketSize G) :=
  Fintype.equivFinOfCardEq (s.card_listedBuyer G)

noncomputable def goodEquivFin (hG : G.IsAdmissible) :
    s.MarketGood G ≃ Fin (s.marketSize G) :=
  Fintype.equivFinOfCardEq (by
    rw [s.card_marketGood_eq_buyer G hG, s.card_listedBuyer G])

/-- The source utility matrix in the FE paper's square `Fin A` interface. -/
noncomputable def marketValueFin (hG : G.IsAdmissible) :
    Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ :=
  fun i j => (s.marketUtility G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm j) : ℝ)

/-- The square market has exactly the three source utility values. -/
theorem marketValueFin_threeValues (hG : G.IsAdmissible)
    (i j : Fin (s.marketSize G)) :
    s.marketValueFin G hG i j = 0 ∨
      s.marketValueFin G hG i j = 1 / 2 ∨
      s.marketValueFin G hG i j = 1 := by
  dsimp only [marketValueFin]
  rcases s.marketUtility_threeValues G
    ((s.buyerEquivFin G).symm i)
    ((s.goodEquivFin G hG).symm j) with h | h | h
  · left
    norm_num [h]
  · right; left
    norm_num [h]
  · right; right
    norm_num [h]

end ThresholdMarketScale
end FairDivision.FE.Hardness
