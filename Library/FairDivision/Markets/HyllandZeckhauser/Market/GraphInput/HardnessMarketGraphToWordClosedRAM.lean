import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGraphToWordRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketShortWordBounds
import Mathlib.Tactic

/-!
# Graph-to-market word writer with only numeric height bounds

The short descriptor word hypotheses and individual wire-count bounds
follow from the six role codes, finite vertex indices, and admissible
degree two.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem graphToMarketWord_spec_closed
    (B : ℕ)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B) :
    Spec B
      (fun σ =>
        s.GraphMarketReadyInput G σ ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ ∧
        s.FlatDescriptorLengths G σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      (s.graphToMarketWord (n := n))
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      ((((((graphMarketTablesCost s n +
        (12 * (n * n) + 10)) + 3) +
        (((s.marketVertexUniformCost G + 4) * n + 6) +
          (22 * s.balancingGoodsCount G + 22 +
            5 * (12 * s.marketSize G + 6)))) + 4) +
        expansionCost (s.marketSize G)) +
        (((4 * MarketNumericDecision.marketDecision.height + 28) +
          (20 + 2 * threeValueEntryBitBudget)) *
            (s.marketSize G * s.marketSize G) +
          80 * (s.marketSize G).size + 64)) := by
  have hwire : ∀ v : Fin n,
      s.wireMultiplicity * (G.outNeighbors v).card < B := by
    intro v
    have hdeg : (G.outNeighbors v).card ≤ 2 :=
      (hG.2.2 v).2
    exact (Nat.mul_le_mul_left _ hdeg).trans_lt hwireTwo
  have hscale : s.wireMultiplicity < B := by
    omega
  exact s.graphToMarketWord_spec G hG B
    hGraphB hB6 hUniform hmarketB hmarketSquareB
    hscale hwire
    (s.buyerKindWords_bounded G B hB6)
    (s.buyerOwnerWords_bounded G B (by omega))
    (s.buyerTargetWords_bounded G B (by omega))
    (s.goodKindWords_bounded G hG B hB6)
    (s.goodOwnerWords_bounded G hG B (by omega))

end ThresholdMarketScale
end FairDivision.FE.Hardness
