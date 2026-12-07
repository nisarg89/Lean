import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFiveLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketShortFieldsCommitRAM
import Mathlib.Tactic

/-!
# Market vertex scan through committed descriptor arrays

This combines the counted five-field scan with the balancing suffix
and semantic array commit. The result is the exact short descriptor
boundary used by the pre-existing rectangular market writer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def buildAndCommitMarketFields : Com :=
  .seq (s.buildFiveMarketFields (n := n))
    (commitBuiltMarketFields)

set_option maxHeartbeats 900000 in
theorem buildAndCommitMarketFields_spec
    (B K : ℕ)
    (hnB : n + 1 < B)
    (hB3 : 3 < B)
    (hB5 : 5 < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hscale : s.wireMultiplicity < B)
    (hbkGlobalB : (s.buyerKindBlocksWords G).length < B)
    (hboGlobalB : (s.buyerOwnerBlocksWords G).length < B)
    (hbtGlobalB : (s.buyerTargetBlocksWords G).length < B)
    (hgkGlobalB : (s.goodKindBlocksWords G).length < B)
    (hgoGlobalB : (s.goodOwnerBlocksWords G).length < B)
    (hvertex : s.MarketPerVertexBounds G B K)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
    Spec B
      (fun σ =>
        s.MarketPersistentMemory G σ ∧
        (σ.arrs "market.short.buyerKind").length =
          (s.buyerKindBlocksWords G).length ∧
        (σ.arrs "market.short.buyerOwner").length =
          (s.buyerOwnerBlocksWords G).length ∧
        (σ.arrs "market.short.buyerTarget").length =
          (s.buyerTargetBlocksWords G).length ∧
        (σ.arrs "market.short.goodKind").length =
          (s.goodKindBlocksWords G).length ∧
        (σ.arrs "market.short.goodOwner").length =
          (s.goodOwnerBlocksWords G).length)
      (s.buildAndCommitMarketFields (n := n))
      (fun _ τ =>
        s.ShortDescriptorArrays G hG τ ∧
        s.GlobalShortDescriptorArrays G hG τ)
      (((K + 4) * n + 6) +
        (22 * s.balancingGoodsCount G + 22 +
          5 * (12 * s.marketSize G + 6))) := by
  intro σ hσ
  obtain ⟨υ, hrBuild, hbk, hbo, hbt,
      hgk, hgo, _, hmem⟩ :=
    (s.buildFiveMarketFields_spec G hG B K
      hnB hB3 hNB hUniform hmarketB hscale
      hbkGlobalB hboGlobalB hbtGlobalB
      hgkGlobalB hgoGlobalB hvertex) σ hσ
  obtain ⟨τ, hrCommit, hshort, hglobal⟩ :=
    (s.commitBuiltMarketFields_spec G hG B
      (by omega) hmarketB hB5
      hbuyerKind hbuyerOwner hbuyerTarget
      hgoodKind hgoodOwner) υ
      ⟨hbk, hbo, hbt, hgk, hgo, hmem⟩
  exact ⟨τ, hrBuild.seq hrCommit, hshort, hglobal⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
