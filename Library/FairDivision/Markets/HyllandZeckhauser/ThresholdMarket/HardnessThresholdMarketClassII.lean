import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketClassI

/-!
# Lower-link class (ii) in the three-value threshold source market

Every lower-link buyer is pointwise dominated by a floor buyer at the same
threshold vertex, and that floor buyer belongs to the proved class (i).
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Every lower-link buyer satisfies the FE class-(ii) source promise. -/
theorem lowerBuyer_sourceClassII (hG : G.IsAdmissible)
    (v : Fin n) (a : Fin (s.lowerLinks (G.inNeighbors v).card)) :
    SourceClassII (s.marketValueFin G hG)
      ((s.buyerEquivFin G)
        (⟨v, .inl a⟩ : s.ListedBuyer G)) := by
  have ho := (hG.2.2 v).1
  have hfloor := s.floorBuyers_eq_four_supply_add_one
    (G.outNeighbors v).card ho
  have hpos : 0 < s.floorBuyers (G.outNeighbors v).card := by omega
  let b : Fin (s.floorBuyers (G.outNeighbors v).card) := ⟨0, hpos⟩
  refine ⟨(s.buyerEquivFin G)
    (⟨v, .inr (.inr (.inl b))⟩ : s.ListedBuyer G), ?_,
    s.floorBuyer_sourceClassI G hG v b⟩
  intro g
  have hu := s.lowerUtility_le_floor G v a b
    ((s.goodEquivFin G hG).symm g)
  dsimp only [marketValueFin]
  simp only [Equiv.symm_apply_apply]
  exact_mod_cast hu

end ThresholdMarketScale
end FairDivision.FE.Hardness
