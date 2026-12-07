import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleMembership
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleUtility

/-!
# Source-market valuation bounds on named finite good groups

The utility table is phrased in good-role tags. These lemmas replace the tags
by the actual finite groups used in the FE source-class promises. They remain
at the typed-market level; the square-Fin transport is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A floor-reference anchor values exactly her named reference goods. -/
theorem floorAnchorUtility_namedIndicator (v : Fin n)
    (a : Fin (s.floorAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inl a))))⟩ g =
      if g ∈ s.floorReferenceGoodSet G v then 1 else 0 := by
  rw [s.floorAnchorUtility_roleIndicator G v a g]
  by_cases hg : g ∈ s.floorReferenceGoodSet G v
  · have hr := (s.mem_floorReferenceGoodSet_iff_goodRole G v g).mp hg
    simp [hg, hr]
  · have hr : s.goodRole G g ≠ .floorReference v := by
      intro hrole
      exact hg ((s.mem_floorReferenceGoodSet_iff_goodRole G v g).mpr hrole)
    simp [hg, hr]

/-- An upper-reference anchor values exactly her named reference goods. -/
theorem upperAnchorUtility_namedIndicator (v : Fin n)
    (a : Fin (s.upperAnchors (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inr (.inr (.inr a))))⟩ g =
      if g ∈ s.upperReferenceGoodSet G v then 1 else 0 := by
  rw [s.upperAnchorUtility_roleIndicator G v a g]
  by_cases hg : g ∈ s.upperReferenceGoodSet G v
  · have hr := (s.mem_upperReferenceGoodSet_iff_goodRole G v g).mp hg
    simp [hg, hr]
  · have hr : s.goodRole G g ≠ .upperReference v := by
      intro hrole
      exact hg ((s.mem_upperReferenceGoodSet_iff_goodRole G v g).mpr hrole)
    simp [hg, hr]

/-- Floor buyers' utility is dominated by the named reference and
low-plus-middle goods. -/
theorem floorUtility_le_namedIndicators (v : Fin n)
    (a : Fin (s.floorBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inr (.inl a))⟩ g ≤
      (if g ∈ s.floorReferenceGoodSet G v then (1 : ℚ) else 0) +
      (if g ∈ s.lowMiddleGoodSet G v then (1 : ℚ) else 0) := by
  simpa only [s.mem_floorReferenceGoodSet_iff_goodRole G v g,
    s.mem_lowMiddleGoodSet_iff_goodRole G v g] using
    s.floorUtility_le_roleIndicators G v a g

/-- Upper buyers' utility is at most half outside their named high group. -/
theorem upperUtility_le_namedHigh (v : Fin n)
    (a : Fin (s.upperBuyers (G.outNeighbors v).card))
    (g : s.MarketGood G) :
    s.marketUtility G ⟨v, .inr (.inl a)⟩ g ≤
      if g ∈ s.highGoodSet G v then 1 else 1 / 2 := by
  simpa only [s.mem_highGoodSet_iff_goodRole G v g] using
    s.upperUtility_le_highRole G v a g

/-- Wire buyers have the analogous high-group bound at the edge head. -/
theorem wireUtility_le_namedHigh (u : Fin n) (v : G.outNeighbors u)
    (a : Fin s.wireMultiplicity) (g : s.MarketGood G) :
    s.marketUtility G ⟨u, .inr (.inr (.inr (.inl (a, v))))⟩ g ≤
      if g ∈ s.highGoodSet G v.1 then 1 else 1 / 2 := by
  simpa only [s.mem_highGoodSet_iff_goodRole G v.1 g] using
    s.wireUtility_le_highRole G u v a g

end ThresholdMarketScale
end FairDivision.FE.Hardness
