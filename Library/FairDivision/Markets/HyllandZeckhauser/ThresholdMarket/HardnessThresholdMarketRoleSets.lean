import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin

/-!
# Explicit finite populations in the source threshold market

These images are the named buyer and good groups in the three-value
restricted-HZ source construction. They retain the graph vertex and the
ordinal within each group, so subsequent class promises and price arguments
can use exact finite sums rather than informal multiplicities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The floor-buyer population at one threshold vertex. -/
def floorBuyerSet (v : Fin n) : Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin (s.floorBuyers (G.outNeighbors v).card) =>
    (⟨v, .inr (.inr (.inl t))⟩ : s.ListedBuyer G))

/-- The lower-link buyer population at one threshold vertex. -/
def lowerBuyerSet (v : Fin n) : Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin (s.lowerLinks (G.inNeighbors v).card) =>
    (⟨v, .inl t⟩ : s.ListedBuyer G))

/-- The upper-buyer population at one threshold vertex. -/
def upperBuyerSet (v : Fin n) : Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin (s.upperBuyers (G.outNeighbors v).card) =>
    (⟨v, .inr (.inl t)⟩ : s.ListedBuyer G))

/-- The floor-reference anchor population at one threshold vertex. -/
def floorAnchorSet (v : Fin n) : Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin (s.floorAnchors (G.outNeighbors v).card) =>
    (⟨v, .inr (.inr (.inr (.inr (.inl t))))⟩ : s.ListedBuyer G))

/-- The upper-reference anchor population at one threshold vertex. -/
def upperAnchorSet (v : Fin n) : Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin (s.upperAnchors (G.outNeighbors v).card) =>
    (⟨v, .inr (.inr (.inr (.inr (.inr t))))⟩ : s.ListedBuyer G))

/-- The `K` buyers on an actual directed wire from `u` to `v`. -/
def wireBuyerSet (u : Fin n) (v : G.outNeighbors u) :
    Finset (s.ListedBuyer G) :=
  Finset.univ.image (fun t : Fin s.wireMultiplicity =>
    (⟨u, .inr (.inr (.inr (.inl (t, v))))⟩ : s.ListedBuyer G))

/-- Low goods at one threshold vertex. -/
def lowGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  Finset.univ.image (fun t : Fin (s.lowGoods (G.outNeighbors v).card) =>
    (.inl ⟨v, .inl t⟩ : s.MarketGood G))

/-- Middle goods at one threshold vertex. -/
def middleGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  Finset.univ.image (fun t : Fin (s.middleGoods (G.outNeighbors v).card) =>
    (.inl ⟨v, .inr (.inl t)⟩ : s.MarketGood G))

/-- High goods at one threshold vertex. -/
def highGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  Finset.univ.image (fun t : Fin s.highGoods =>
    (.inl ⟨v, .inr (.inr (.inl t))⟩ : s.MarketGood G))

/-- Floor-reference goods at one threshold vertex. -/
def floorReferenceGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  Finset.univ.image
    (fun t : Fin (s.floorReferenceGoods (G.outNeighbors v).card) =>
      (.inl ⟨v, .inr (.inr (.inr (.inl t)))⟩ : s.MarketGood G))

/-- Upper-reference goods at one threshold vertex. -/
def upperReferenceGoodSet (v : Fin n) : Finset (s.MarketGood G) :=
  Finset.univ.image
    (fun t : Fin (s.upperReferenceGoods (G.outNeighbors v).card) =>
      (.inl ⟨v, .inr (.inr (.inr (.inr t)))⟩ : s.MarketGood G))


/-- The named floor population has its prescribed multiplicity. -/
theorem floorBuyerSet_card (v : Fin n) :
    (s.floorBuyerSet G v).card = s.floorBuyers (G.outNeighbors v).card := by
  classical
  unfold floorBuyerSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named high-good group has the fixed supply of 32. -/
theorem highGoodSet_card (v : Fin n) :
    (s.highGoodSet G v).card = s.highGoods := by
  classical
  unfold highGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named lowerBuyerSet fiber has its prescribed source multiplicity. -/
theorem lowerBuyerSet_card (v : Fin n) :
    (s.lowerBuyerSet G v).card = s.lowerLinks (G.inNeighbors v).card := by
  classical
  unfold lowerBuyerSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named upperBuyerSet fiber has its prescribed source multiplicity. -/
theorem upperBuyerSet_card (v : Fin n) :
    (s.upperBuyerSet G v).card = s.upperBuyers (G.outNeighbors v).card := by
  classical
  unfold upperBuyerSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named floorAnchorSet fiber has its prescribed source multiplicity. -/
theorem floorAnchorSet_card (v : Fin n) :
    (s.floorAnchorSet G v).card = s.floorAnchors (G.outNeighbors v).card := by
  classical
  unfold floorAnchorSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named upperAnchorSet fiber has its prescribed source multiplicity. -/
theorem upperAnchorSet_card (v : Fin n) :
    (s.upperAnchorSet G v).card = s.upperAnchors (G.outNeighbors v).card := by
  classical
  unfold upperAnchorSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named wireBuyerSet fiber has its prescribed source multiplicity. -/
theorem wireBuyerSet_card (u : Fin n) (v : G.outNeighbors u) :
    (s.wireBuyerSet G u v).card = s.wireMultiplicity := by
  classical
  unfold wireBuyerSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named lowGoodSet fiber has its prescribed source multiplicity. -/
theorem lowGoodSet_card (v : Fin n) :
    (s.lowGoodSet G v).card = s.lowGoods (G.outNeighbors v).card := by
  classical
  unfold lowGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named middleGoodSet fiber has its prescribed source multiplicity. -/
theorem middleGoodSet_card (v : Fin n) :
    (s.middleGoodSet G v).card = s.middleGoods (G.outNeighbors v).card := by
  classical
  unfold middleGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named floorReferenceGoodSet fiber has its prescribed source multiplicity. -/
theorem floorReferenceGoodSet_card (v : Fin n) :
    (s.floorReferenceGoodSet G v).card = s.floorReferenceGoods (G.outNeighbors v).card := by
  classical
  unfold floorReferenceGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

/-- The named upperReferenceGoodSet fiber has its prescribed source multiplicity. -/
theorem upperReferenceGoodSet_card (v : Fin n) :
    (s.upperReferenceGoodSet G v).card = s.upperReferenceGoods (G.outNeighbors v).card := by
  classical
  unfold upperReferenceGoodSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

end ThresholdMarketScale
end FairDivision.FE.Hardness
