import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadCostEnvelope
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerKindGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGoodKindGroupRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetConstantGroupRAM
import Mathlib.Tactic

/-!
# A graph-independent allowance for one market vertex body

The eleven role-count expressions have fixed syntax at fixed market
scale. Every local buyer and good group has at most the per-vertex
buyer population. The only source-dimension-dependent part of one
body is its bounded wire-neighbor scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketGroupCountExpr MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Sum of every fixed role-count expression size. -/
def allGroupExpressionSizes : ℕ :=
  ((Group.lower.expr s).size +
    (Group.upper.expr s).size +
    (Group.floor.expr s).size +
    (Group.wire.expr s).size +
    (Group.floorAnchor.expr s).size +
    (Group.upperAnchor.expr s).size +
    (Group.low.expr s).size +
    (Group.middle.expr s).size +
    (Group.high.expr s).size +
    (Group.floorReference.expr s).size +
    (Group.upperReference.expr s).size)

theorem groupExpressionSize_le_sum
    (g : Group) :
    (g.expr s).size ≤ s.allGroupExpressionSizes := by
  cases g <;> unfold allGroupExpressionSizes <;>
    omega

/-- Fixed-scale linear-in-`n` allowance for one descriptor vertex. -/
def marketVertexCostBound : ℕ :=
  400 * (s.perVertexBuyerBound + 1) +
    20 * s.allGroupExpressionSizes +
    (wireTargetStepCost n + 4) *
      (s.wireMultiplicity * 2) +
    (buyerCountExpr s).size +
    (goodCountExpr s).size + 100

include hG in
theorem buyerGroupSize_le_perVertexBound
    (v : Fin n) (g : BuyerGroup) :
    s.buyerGroupSize G v g ≤
      s.perVertexBuyerBound := by
  have hgroup := s.buyerGroupEnd_le G v g
  have hbuyer := s.listedBuyersAt_le_perVertexBuyerBound
    (G.inNeighbors v).card (G.outNeighbors v).card
    ((hG.2.2 v).2)
  omega

include hG in
theorem goodGroupSize_le_perVertexBound
    (v : Fin n) (g : GoodGroup) :
    s.goodGroupSize G v g ≤
      s.perVertexBuyerBound := by
  have hgroup := s.goodGroupEnd_le G v g
  have hgood := s.listedGoodsAt_le_listedBuyersAt
    (G.inNeighbors v).card (G.outNeighbors v).card
    (hG.2.1 v) ((hG.2.2 v).1)
  have hbuyer := s.listedBuyersAt_le_perVertexBuyerBound
    (G.inNeighbors v).card (G.outNeighbors v).card
    ((hG.2.2 v).2)
  omega

include hG in
theorem localBuyerWords_length_le
    (v : Fin n) :
    (s.buyerBlockKindWords G v).length ≤
      s.perVertexBuyerBound ∧
    (s.buyerBlockOwnerWords G v).length ≤
      s.perVertexBuyerBound ∧
    (s.buyerBlockTargetWords G v).length ≤
      s.perVertexBuyerBound := by
  have hbuyer := s.listedBuyersAt_le_perVertexBuyerBound
    (G.inNeighbors v).card (G.outNeighbors v).card
    ((hG.2.2 v).2)
  simpa [buyerBlockKindWords, buyerBlockOwnerWords,
    buyerBlockTargetWords,
    s.buyerBlockDescriptors_length G v] using
    (show s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card ≤ s.perVertexBuyerBound ∧
      s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card ≤ s.perVertexBuyerBound ∧
      s.listedBuyersAt
        (G.inNeighbors v).card
        (G.outNeighbors v).card ≤ s.perVertexBuyerBound
      from ⟨hbuyer, hbuyer, hbuyer⟩)

include hG in
theorem localGoodWords_length_le
    (v : Fin n) :
    (s.goodBlockKindWords G v).length ≤
      s.perVertexBuyerBound ∧
    (s.goodBlockOwnerWords G v).length ≤
      s.perVertexBuyerBound := by
  have hgood := s.listedGoodsAt_le_listedBuyersAt
    (G.inNeighbors v).card (G.outNeighbors v).card
    (hG.2.1 v) ((hG.2.2 v).1)
  have hbuyer := s.listedBuyersAt_le_perVertexBuyerBound
    (G.inNeighbors v).card (G.outNeighbors v).card
    ((hG.2.2 v).2)
  have hbound : s.listedGoodsAt
      (G.outNeighbors v).card ≤
      s.perVertexBuyerBound := hgood.trans hbuyer
  simpa [goodBlockKindWords, goodBlockOwnerWords,
    s.goodBlockDescriptors_length G v] using
    (show s.listedGoodsAt (G.outNeighbors v).card ≤
        s.perVertexBuyerBound ∧
      s.listedGoodsAt (G.outNeighbors v).card ≤
        s.perVertexBuyerBound from ⟨hbound, hbound⟩)

include hG in
theorem writeAndCopyVertexCost_le_bound
    (v : Fin n) :
    s.writeAndCopyVertexCost G v ≤
      s.marketVertexCostBound (n := n) := by
  let P := s.perVertexBuyerBound
  let E := s.allGroupExpressionSizes
  have hBuyer : s.listedBuyersAt
      (G.inNeighbors v).card
      (G.outNeighbors v).card ≤ P :=
    s.listedBuyersAt_le_perVertexBuyerBound
      (G.inNeighbors v).card (G.outNeighbors v).card
      ((hG.2.2 v).2)
  have hGood : s.listedGoodsAt
      (G.outNeighbors v).card ≤ P :=
    (s.listedGoodsAt_le_listedBuyersAt
      (G.inNeighbors v).card (G.outNeighbors v).card
      (hG.2.1 v) ((hG.2.2 v).1)).trans hBuyer
  have hWire : s.wireMultiplicity *
      (G.outNeighbors v).card ≤
        s.wireMultiplicity * 2 :=
    Nat.mul_le_mul_left _ ((hG.2.2 v).2)
  have hBuyerGroups : ∀ g : BuyerGroup,
      s.buyerGroupSize G v g ≤ P :=
    fun g => s.buyerGroupSize_le_perVertexBound G hG v g
  have hGoodGroups : ∀ g : GoodGroup,
      s.goodGroupSize G v g ≤ P :=
    fun g => s.goodGroupSize_le_perVertexBound G hG v g
  have hExpr : ∀ g : Group,
      (g.expr s).size ≤ E :=
    fun g => s.groupExpressionSize_le_sum g
  rcases s.localBuyerWords_length_le G hG v with
    ⟨hBuyerKind, hBuyerOwner, hBuyerTarget⟩
  rcases s.localGoodWords_length_le G hG v with
    ⟨hGoodKind, hGoodOwner⟩
  have hWireCost :
      (wireTargetStepCost n + 4) *
        (s.wireMultiplicity * (G.outNeighbors v).card) ≤
      (wireTargetStepCost n + 4) *
        (s.wireMultiplicity * 2) :=
    Nat.mul_le_mul_left _ hWire
  unfold writeAndCopyVertexCost localVertexCost
    localFiveFieldsCost localBuyerFieldsCost
    localGoodFieldsCost buyerKindsCost
    goodKindsCost buyerTargetsCost
    buyerTargetsHeadCost buyerTargetsTailCost
    buyerKindGroupCost goodKindGroupCost
    buyerTargetConstantGroupCost
    fiveCopyCost buyerCopyCost goodCopyCost
    marketVertexCostBound
  dsimp [P, E] at *
  have hB₁ := hBuyerGroups .lower
  have hB₂ := hBuyerGroups .upper
  have hB₃ := hBuyerGroups .floor
  have hB₄ := hBuyerGroups .wire
  have hB₅ := hBuyerGroups .floorAnchor
  have hB₆ := hBuyerGroups .upperAnchor
  have hG₁ := hGoodGroups .low
  have hG₂ := hGoodGroups .middle
  have hG₃ := hGoodGroups .high
  have hG₄ := hGoodGroups .floorReference
  have hG₅ := hGoodGroups .upperReference
  have hE₁ := hExpr .lower
  have hE₂ := hExpr .upper
  have hE₃ := hExpr .floor
  have hE₄ := hExpr .wire
  have hE₅ := hExpr .floorAnchor
  have hE₆ := hExpr .upperAnchor
  have hE₇ := hExpr .low
  have hE₈ := hExpr .middle
  have hE₉ := hExpr .high
  have hE₁₀ := hExpr .floorReference
  have hE₁₁ := hExpr .upperReference
  simp only [BuyerGroup.countGroup, GoodGroup.countGroup]
  omega

include hG in
theorem marketVertexUniformCost_le_bound :
    s.marketVertexUniformCost G ≤
      s.marketVertexCostBound (n := n) + 4 := by
  unfold marketVertexUniformCost
  apply Finset.sup_le
  intro v _
  exact Nat.add_le_add_right
    (s.writeAndCopyVertexCost_le_bound G hG v) 4

end ThresholdMarketScale
end FairDivision.FE.Hardness
