import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketUtility

/-!
# Utility identities within the typed threshold-market populations

The ordinal identifying a buyer inside a named population does not affect
her utility row. The lower-link row is pointwise dominated by the floor row
at the same threshold vertex. These are the valuation facts needed for the
four-class FE source promise; they make no equilibrium or runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A good's role determines its utility column for every buyer. -/
theorem marketUtility_eq_of_goodRole_eq (b : s.ListedBuyer G)
    (g h : s.MarketGood G)
    (hrole : s.goodRole G g = s.goodRole G h) :
    s.marketUtility G b g = s.marketUtility G b h := by
  unfold marketUtility
  cases hb : s.buyerRole G b <;> simp only [hb, hrole]

/-- A buyer's role determines the entire utility row. -/
theorem marketUtility_eq_of_buyerRole_eq
    (b c : s.ListedBuyer G) (g : s.MarketGood G)
    (hrole : s.buyerRole G b = s.buyerRole G c) :
    s.marketUtility G b g = s.marketUtility G c g := by
  unfold marketUtility
  rw [hrole]

/-- Floor-reference anchors value exactly their named reference role. -/
theorem floorAnchorUtility_roleIndicator (v : Fin n)
    (a : Fin (s.floorAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inl a))))⟩ g =
      if s.goodRole G g = .floorReference v then 1 else 0 := by
  rfl

/-- Upper-reference anchors value exactly their named reference role. -/
theorem upperAnchorUtility_roleIndicator (v : Fin n)
    (a : Fin (s.upperAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inr a))))⟩ g =
      if s.goodRole G g = .upperReference v then 1 else 0 := by
  rfl

/-- Floor buyers at one vertex have identical valuation rows. -/
theorem floorUtility_eq (v : Fin n)
    (a b : Fin (s.floorBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inl a))⟩ g =
      s.marketUtility G ⟨v, .inr (.inr (.inl b))⟩ g := by
  rfl

/-- Lower-link buyers at one vertex have identical valuation rows. -/
theorem lowerUtility_eq (v : Fin n)
    (a b : Fin (s.lowerLinks (G.inNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inl a⟩ g =
      s.marketUtility G ⟨v, .inl b⟩ g := by
  rfl

/-- Upper buyers at one vertex have identical valuation rows. -/
theorem upperUtility_eq (v : Fin n)
    (a b : Fin (s.upperBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inl a)⟩ g =
      s.marketUtility G ⟨v, .inr (.inl b)⟩ g := by
  rfl

/-- Each wire population has identical valuation rows. -/
theorem wireUtility_eq (u : Fin n) (v : G.outNeighbors u)
    (a b : Fin s.wireMultiplicity) (g : s.MarketGood G) :
    s.marketUtility G ⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ g =
      s.marketUtility G ⟨u, .inr (.inr (.inr (.inl (b, v))))⟩ g := by
  rfl

/-- Floor-reference anchors at one vertex have identical rows. -/
theorem floorAnchorUtility_eq (v : Fin n)
    (a b : Fin (s.floorAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inl a))))⟩ g =
      s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inl b))))⟩ g := by
  rfl

/-- Upper-reference anchors at one vertex have identical rows. -/
theorem upperAnchorUtility_eq (v : Fin n)
    (a b : Fin (s.upperAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inr a))))⟩ g =
      s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inr b))))⟩ g := by
  rfl

/-- A floor buyer's utility is dominated by the indicator of her
reference goods plus that of her low and middle goods. -/
theorem floorUtility_le_roleIndicators (v : Fin n)
    (a : Fin (s.floorBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inl a))⟩ g ≤
      (if s.goodRole G g = .floorReference v then (1 : ℚ) else 0) +
      (if s.goodRole G g = .low v ∨ s.goodRole G g = .middle v
        then (1 : ℚ) else 0) := by
  by_cases hlow : s.goodRole G g = .low v
  · simp [marketUtility, buyerRole, hlow] <;> norm_num
  by_cases hmiddle : s.goodRole G g = .middle v
  · simp [marketUtility, buyerRole, hlow, hmiddle]
  by_cases href : s.goodRole G g = .floorReference v
  · simp [marketUtility, buyerRole, hlow, hmiddle, href]
  · simp [marketUtility, buyerRole, hlow, hmiddle, href]

/-- Upper buyers value their high group at at most one and every
other good at at most one half. -/
theorem upperUtility_le_highRole (v : Fin n)
    (a : Fin (s.upperBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inl a)⟩ g ≤
      if s.goodRole G g = .high v then 1 else 1 / 2 := by
  simp only [marketUtility, buyerRole]
  split_ifs <;> norm_num

/-- Wire buyers have the same high-group/half-value bound at their head. -/
theorem wireUtility_le_highRole (u : Fin n) (v : G.outNeighbors u)
    (a : Fin s.wireMultiplicity) (g : s.MarketGood G) :
    s.marketUtility G ⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ g ≤
      if s.goodRole G g = .high v.1 then 1 else 1 / 2 := by
  simp only [marketUtility, buyerRole]
  split_ifs <;> norm_num

/-- A lower-link buyer is pointwise dominated by every floor buyer at
that vertex. The only extra floor approval is her reference group. -/
theorem lowerUtility_le_floor (v : Fin n)
    (a : Fin (s.lowerLinks (G.inNeighbors v).card))
    (b : Fin (s.floorBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inl a⟩ g ≤
      s.marketUtility G ⟨v, .inr (.inr (.inl b))⟩ g := by
  simp only [marketUtility, buyerRole]
  split_ifs <;> simp_all <;> norm_num

end ThresholdMarketScale
end FairDivision.FE.Hardness
