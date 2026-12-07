import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketCounts

/-!
# Tagged buyers and goods for the threshold-market construction

The finite sums keep the six buyer populations and five listed good groups
separate. Wire buyers carry an actual outgoing neighbor, so the cardinality
of their type is precisely `K * outdegree`. A final type of zero-valued
balancing goods makes the good count equal the buyer count. The utility
lookup and eventual serialization into square `Fin N` tables come later.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Six buyer classes charged to a vertex: lower links, upper buyers,
floors, outgoing wires, floor anchors, and upper anchors. -/
abbrev LocalBuyer (v : Fin n) : Type :=
  Fin (s.lowerLinks (G.inNeighbors v).card) ⊕
  Fin (s.upperBuyers (G.outNeighbors v).card) ⊕
  Fin (s.floorBuyers (G.outNeighbors v).card) ⊕
  (Fin s.wireMultiplicity × G.outNeighbors v) ⊕
  Fin (s.floorAnchors (G.outNeighbors v).card) ⊕
  Fin (s.upperAnchors (G.outNeighbors v).card)

/-- Five listed good groups at each vertex. -/
abbrev LocalListedGood (v : Fin n) : Type :=
  Fin (s.lowGoods (G.outNeighbors v).card) ⊕
  Fin (s.middleGoods (G.outNeighbors v).card) ⊕
  Fin s.highGoods ⊕
  Fin (s.floorReferenceGoods (G.outNeighbors v).card) ⊕
  Fin (s.upperReferenceGoods (G.outNeighbors v).card)

abbrev ListedBuyer : Type := Σ v : Fin n, s.LocalBuyer G v
abbrev ListedGood : Type := Σ v : Fin n, s.LocalListedGood G v
abbrev MarketGood : Type := s.ListedGood G ⊕ Fin (s.balancingGoodsCount G)

/-- The tagged buyer populations have the intended local count. -/
theorem card_localBuyer (v : Fin n) :
    Fintype.card (s.LocalBuyer G v) =
      s.listedBuyersAt (G.inNeighbors v).card (G.outNeighbors v).card := by
  have hwire : Fintype.card (Fin s.wireMultiplicity × G.outNeighbors v) =
      s.wireMultiplicity * (G.outNeighbors v).card := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  simp only [LocalBuyer, Fintype.card_sum, Fintype.card_fin, hwire]
  unfold listedBuyersAt
  simp only [add_assoc]

/-- The listed goods have the intended local count. -/
theorem card_localListedGood (v : Fin n) :
    Fintype.card (s.LocalListedGood G v) =
      s.listedGoodsAt (G.outNeighbors v).card := by
  simp only [LocalListedGood, Fintype.card_sum, Fintype.card_fin]
  unfold listedGoodsAt
  simp only [add_assoc]

/-- Counting tagged buyers recovers the numerical total. -/
theorem card_listedBuyer :
    Fintype.card (s.ListedBuyer G) = s.totalListedBuyers G := by
  simp [ListedBuyer, totalListedBuyers, s.card_localBuyer G]

/-- Counting tagged listed goods recovers the numerical total. -/
theorem card_listedGood :
    Fintype.card (s.ListedGood G) = s.totalListedGoods G := by
  simp [ListedGood, totalListedGoods, s.card_localListedGood G]

/-- With balancing goods, the market type has exactly as many goods as
buyers for every admissible graph. -/
theorem card_marketGood_eq_buyer (hG : G.IsAdmissible) :
    Fintype.card (s.MarketGood G) = Fintype.card (s.ListedBuyer G) := by
  rw [s.card_listedBuyer G]
  simpa only [MarketGood, Fintype.card_sum, Fintype.card_fin,
    s.card_listedGood G] using s.listedGoods_add_balancing_eq_buyers G hG

end ThresholdMarketScale
end FairDivision.FE.Hardness
