import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadHeaderAndEmitRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLinearSize
import Mathlib.Tactic

/-!
# Size envelope for the costed graph-to-market reader

All dimensions and balancing tails in the writer are linear in the
source-graph vertex count at fixed scale. This module isolates the one
remaining local cost estimate: a graph-independent allowance `C` for
one vertex body. After that estimate is supplied, the full instruction
count has an explicit polynomial majorant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketFlatSourceIndexRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem balancingGoodsCount_le_marketSize :
    s.balancingGoodsCount G ≤ s.marketSize G := by
  change s.totalListedBuyers G - s.totalListedGoods G ≤
    s.totalListedBuyers G
  exact Nat.sub_le _ _

include hG in
theorem balancingGoodsCount_le_linear :
    s.balancingGoodsCount G ≤
      n * s.perVertexBuyerBound :=
  (s.balancingGoodsCount_le_marketSize G).trans
    (s.marketSize_le_linear G hG)

/-- A symbolic polynomial once `s` and the vertex-body allowance are
fixed; all occurrences of `n` have bounded degree. -/
def graphReadEmitEnvelope (C : ℕ) : ℕ :=
  let M := n * s.perVertexBuyerBound
  (12 * (n * n) + 6) +
    (2 + (((((graphMarketTablesCost s n +
      (12 * (n * n) + 10)) + 3) +
      (((C + 4) * n + 6) +
        (22 * M + 22 + 5 * (12 * M + 6)))) + 4) +
      expansionCost M) +
      (((4 * MarketNumericDecision.marketDecision.height + 28) +
        (20 + 2 * threeValueEntryBitBudget)) *
          (M * M) + 80 * M + 64))

include hG in
theorem readGraphEmitCost_le_envelope
    (C : ℕ)
    (hvertex : s.marketVertexUniformCost G ≤ C) :
    s.readGraphEmitCost G ≤
      s.graphReadEmitEnvelope (n := n) C := by
  let M := n * s.perVertexBuyerBound
  have hmarket : s.marketSize G ≤ M :=
    s.marketSize_le_linear G hG
  have hbalancing : s.balancingGoodsCount G ≤ M :=
    (s.balancingGoodsCount_le_marketSize G).trans hmarket
  have hsquare :
      s.marketSize G * s.marketSize G ≤ M * M :=
    Nat.mul_le_mul hmarket hmarket
  have hsize : (s.marketSize G).size ≤ M :=
    (Nat.size_le_size hmarket).trans
      (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hexpansion :
      expansionCost (s.marketSize G) ≤ expansionCost M := by
    unfold expansionCost
    have hrow :
        (11 + (sourceIndexExpr .row).size + 4) *
          (s.marketSize G * s.marketSize G) ≤
        (11 + (sourceIndexExpr .row).size + 4) * (M * M) :=
      Nat.mul_le_mul_left _ hsquare
    have hcolumn :
        (11 + (sourceIndexExpr .column).size + 4) *
          (s.marketSize G * s.marketSize G) ≤
        (11 + (sourceIndexExpr .column).size + 4) * (M * M) :=
      Nat.mul_le_mul_left _ hsquare
    omega
  dsimp [readGraphEmitCost, graphReadEmitEnvelope, M]
  have hvertexTerm :
      (s.marketVertexUniformCost G + 4) * n ≤
        (C + 4) * n :=
    Nat.mul_le_mul_right n (Nat.add_le_add_right hvertex 4)
  have hbalancingTerm :
      22 * s.balancingGoodsCount G ≤ 22 * M :=
    Nat.mul_le_mul_left 22 hbalancing
  have hmarketTerm :
      5 * (12 * s.marketSize G + 6) ≤
        5 * (12 * M + 6) := by
    gcongr
  have htableTerm :
      ((4 * MarketNumericDecision.marketDecision.height + 28) +
        (20 + 2 * threeValueEntryBitBudget)) *
        (s.marketSize G * s.marketSize G) ≤
      ((4 * MarketNumericDecision.marketDecision.height + 28) +
        (20 + 2 * threeValueEntryBitBudget)) * (M * M) :=
    Nat.mul_le_mul_left _ hsquare
  have hheaderTerm :
      80 * (s.marketSize G).size ≤ 80 * M :=
    Nat.mul_le_mul_left 80 hsize
  dsimp only [M] at hexpansion hbalancingTerm hmarketTerm htableTerm hheaderTerm
  omega

end ThresholdMarketScale
end FairDivision.FE.Hardness
