import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriteLocalVertexRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketCopyFiveFieldsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalBlockCountsAt
import Mathlib.Tactic

/-!
# One complete market-descriptor vertex pass

The fixed local descriptor writer is followed by the five global
segment copies. The returned five prefixes are at vertex `v+1`,
ready for the next counted-loop iteration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeAndCopyVertex : Com :=
  .seq (s.writeLocalVertex)
    (copyLocalFiveFields)

def writeAndCopyVertexCost : ℕ :=
  s.localVertexCost G v + s.fiveCopyCost G v

include hG in
theorem writeAndCopyVertex_run
    (B : ℕ)
    (hnB : n + 1 < B)
    (hB3 : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hscale : s.wireMultiplicity < B)
    (hwire : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (hbkLocalB : (s.buyerBlockKindWords G v).length < B)
    (hboLocalB : (s.buyerBlockOwnerWords G v).length < B)
    (hbtLocalB : (s.buyerBlockTargetWords G v).length < B)
    (hgkLocalB : (s.goodBlockKindWords G v).length < B)
    (hgoLocalB : (s.goodBlockOwnerWords G v).length < B)
    (hbkGlobalB : (s.buyerKindBlocksWords G).length < B)
    (hboGlobalB : (s.buyerOwnerBlocksWords G).length < B)
    (hbtGlobalB : (s.buyerTargetBlocksWords G).length < B)
    (hgkGlobalB : (s.goodKindBlocksWords G).length < B)
    (hgoGlobalB : (s.goodOwnerBlocksWords G).length < B)
    (hbkWords : ∀ w ∈ s.buyerBlockKindWords G v, w < B)
    (hboWords : ∀ w ∈ s.buyerBlockOwnerWords G v, w < B)
    (hbtWords : ∀ w ∈ s.buyerBlockTargetWords G v, w < B)
    (hgkWords : ∀ w ∈ s.goodBlockKindWords G v, w < B)
    (hgoWords : ∀ w ∈ s.goodBlockOwnerWords G v, w < B)
    (σ : Env)
    (hbkCap : (s.buyerBlockKindWords G v).length ≤
      (σ.arrs "descriptor.buyerKind").length)
    (hboCap : (s.buyerBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.buyerOwner").length)
    (hbtCap : (s.buyerBlockTargetWords G v).length ≤
      (σ.arrs "descriptor.buyerTarget").length)
    (hgkCap : (s.goodBlockKindWords G v).length ≤
      (σ.arrs "descriptor.goodKind").length)
    (hgoCap : (s.goodBlockOwnerWords G v).length ≤
      (σ.arrs "descriptor.goodOwner").length)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n)
    (hbuyerPrefixArray :
      σ.arrs "market.buyerPrefix" = prefixWords
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)))
    (hbuyerLocalArray :
      σ.arrs "market.buyerLocal" =
        s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
    (hgoodPrefixArray :
      σ.arrs "market.goodPrefix" = prefixWords
        (s.goodLocalWords (n := n) (graphOutDegreeWords G)))
    (hgoodLocalArray :
      σ.arrs "market.goodLocal" =
        s.goodLocalWords (n := n) (graphOutDegreeWords G))
    (hbkPrefix : PrefixFilled
      (s.buyerKindBlocksWords G)
      (σ.arrs "market.short.buyerKind")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hboPrefix : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (σ.arrs "market.short.buyerOwner")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hbtPrefix : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (σ.arrs "market.short.buyerTarget")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val))
    (hgkPrefix : PrefixFilled
      (s.goodKindBlocksWords G)
      (σ.arrs "market.short.goodKind")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val))
    (hgoPrefix : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (σ.arrs "market.short.goodOwner")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val)) :
    ∃ τ, Run B (s.writeAndCopyVertex)
      σ τ (s.writeAndCopyVertexCost G v) ∧
      PrefixFilled (s.buyerKindBlocksWords G)
        (τ.arrs "market.short.buyerKind")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerOwnerBlocksWords G)
        (τ.arrs "market.short.buyerOwner")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.buyerTargetBlocksWords G)
        (τ.arrs "market.short.buyerTarget")
        (prefixSum (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
          (v.val + 1)) ∧
      PrefixFilled (s.goodKindBlocksWords G)
        (τ.arrs "market.short.goodKind")
        (prefixSum (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) (v.val + 1)) ∧
      PrefixFilled (s.goodOwnerBlocksWords G)
        (τ.arrs "market.short.goodOwner")
        (prefixSum (s.goodLocalWords (n := n)
          (graphOutDegreeWords G)) (v.val + 1)) ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs "graph.indegree" = graphInDegreeWords G ∧
      τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.arrs "market.buyerPrefix" = prefixWords
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)) ∧
      τ.arrs "market.buyerLocal" =
        s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G) ∧
      τ.arrs "market.goodPrefix" = prefixWords
        (s.goodLocalWords (n := n) (graphOutDegreeWords G)) ∧
      τ.arrs "market.goodLocal" =
        s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrLocal, hbkSource, hboSource,
      hbtSource, hgkSource, hgoSource,
      hinυ, houtυ, hedgesυ, hgraphNυ,
      hvυ, hinTapeυ, houtTapeυ⟩ :=
    s.writeLocalVertex_run G hG v B
      (by omega) hB3 hNB hUniform hscale hwire
      hbkLocalB hboLocalB hbtLocalB
      hgkLocalB hgoLocalB σ
      hbkCap hboCap hbtCap hgkCap hgoCap
      hv hin hout hedges hgraphN
  have hLocalArrays : s.writeLocalVertex.warrs = claimThreeReleaseScale.writeLocalVertex.warrs := rfl
  have hbuyerPrefixυ : υ.arrs "market.buyerPrefix" =
      prefixWords (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) := by
    rw [hrLocal.frame_arr "market.buyerPrefix" (by rw [hLocalArrays]; decide)]
    exact hbuyerPrefixArray
  have hbuyerLocalυ : υ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    rw [hrLocal.frame_arr "market.buyerLocal" (by rw [hLocalArrays]; decide)]
    exact hbuyerLocalArray
  have hgoodPrefixυ : υ.arrs "market.goodPrefix" =
      prefixWords (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) := by
    rw [hrLocal.frame_arr "market.goodPrefix" (by rw [hLocalArrays]; decide)]
    exact hgoodPrefixArray
  have hgoodLocalυ : υ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    rw [hrLocal.frame_arr "market.goodLocal" (by rw [hLocalArrays]; decide)]
    exact hgoodLocalArray
  have hbkPrefixυ : PrefixFilled
      (s.buyerKindBlocksWords G)
      (υ.arrs "market.short.buyerKind")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val) := by
    rw [hrLocal.frame_arr "market.short.buyerKind" (by rw [hLocalArrays]; decide)]
    exact hbkPrefix
  have hboPrefixυ : PrefixFilled
      (s.buyerOwnerBlocksWords G)
      (υ.arrs "market.short.buyerOwner")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val) := by
    rw [hrLocal.frame_arr "market.short.buyerOwner" (by rw [hLocalArrays]; decide)]
    exact hboPrefix
  have hbtPrefixυ : PrefixFilled
      (s.buyerTargetBlocksWords G)
      (υ.arrs "market.short.buyerTarget")
      (prefixSum (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G)) v.val) := by
    rw [hrLocal.frame_arr "market.short.buyerTarget" (by rw [hLocalArrays]; decide)]
    exact hbtPrefix
  have hgkPrefixυ : PrefixFilled
      (s.goodKindBlocksWords G)
      (υ.arrs "market.short.goodKind")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val) := by
    rw [hrLocal.frame_arr "market.short.goodKind" (by rw [hLocalArrays]; decide)]
    exact hgkPrefix
  have hgoPrefixυ : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (υ.arrs "market.short.goodOwner")
      (prefixSum (s.goodLocalWords (n := n)
        (graphOutDegreeWords G)) v.val) := by
    rw [hrLocal.frame_arr "market.short.goodOwner" (by rw [hLocalArrays]; decide)]
    exact hgoPrefix
  obtain ⟨τ, hrCopy, hbkτ, hboτ, hbtτ,
      hgkτ, hgoτ, hvτ, hbuyerPrefixτ,
      hbuyerLocalτ, hgoodPrefixτ, hgoodLocalτ,
      hinTapeτ, houtTapeτ⟩ :=
    s.copyLocalFiveFields_run G v B
      hnB
      (by rw [s.buyerLocalWords_total G]; exact hmarketB)
      (by
        rw [s.goodLocalWords_total G]
        have hle := s.totalListedGoods_le_totalListedBuyers G hG
        exact hle.trans_lt hmarketB)
      hbkGlobalB hboGlobalB hbtGlobalB
      hgkGlobalB hgoGlobalB
      hbkWords hboWords hbtWords hgkWords hgoWords
      (s.buyerLocalWords_at_eq_kindLength G v)
      (s.buyerLocalWords_at_eq_ownerLength G v)
      (s.buyerLocalWords_at_eq_targetLength G v)
      (s.goodLocalWords_at_eq_kindLength G v)
      (s.goodLocalWords_at_eq_ownerLength G v)
      υ hvυ hbuyerPrefixυ hbuyerLocalυ
      hgoodPrefixυ hgoodLocalυ
      hbkSource hboSource hbtSource
      hgkSource hgoSource
      hbkPrefixυ hboPrefixυ hbtPrefixυ
      hgkPrefixυ hgoPrefixυ
  have hinτ : τ.arrs "graph.indegree" =
      graphInDegreeWords G := by
    rw [hrCopy.frame_arr "graph.indegree" (by decide)]
    exact hinυ
  have houtτ : τ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hrCopy.frame_arr "graph.outdegree" (by decide)]
    exact houtυ
  have hedgesτ : τ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [hrCopy.frame_arr "graph.edges" (by decide)]
    exact hedgesυ
  have hgraphNτ : τ.vars "graph.n" = n := by
    rw [hrCopy.frame_var "graph.n" (by decide)]
    exact hgraphNυ
  refine ⟨τ, ?_, hbkτ, hboτ, hbtτ,
    hgkτ, hgoτ, hvτ,
    hinτ, houtτ, hedgesτ, hgraphNτ,
    hbuyerPrefixτ, hbuyerLocalτ,
    hgoodPrefixτ, hgoodLocalτ,
    ?_, ?_⟩
  · simpa [writeAndCopyVertex,
      writeAndCopyVertexCost] using
      hrLocal.seq hrCopy
  · exact hinTapeτ.trans hinTapeυ
  · exact houtTapeτ.trans houtTapeυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
