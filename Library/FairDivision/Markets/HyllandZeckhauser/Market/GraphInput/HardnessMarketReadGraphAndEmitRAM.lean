import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGraphToWordClosedRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphEdgeReadLoopRAM
import Mathlib.Tactic

/-!
# Read a dense graph word and emit its FE market word

The graph's vertex count and edge count are in RAM registers. A fixed
edge reader consumes the dense adjacency words, then the market
writer produces the exact public FE instance bits. This is the
input/output phase for the threshold-graph reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open GraphEdgeReadLoopRAM LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def readGraphAndEmitMarket : Com :=
  .seq readGraphEdges
    (.seq (.assign "market.count" (.var "graph.n"))
      (s.graphToMarketWord (n := n)))

theorem readGraphAndEmitMarket_spec
    (B : ℕ)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hwireTwo : s.wireMultiplicity * 2 < B)
    (tail : List ℕ) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.vars "graph.count" = n * n ∧
        σ.inp = graphEdgeWords G ++ tail ∧
        (σ.arrs "graph.edges").length = n * n ∧
        (σ.arrs "graph.original").length = n * n ∧
        (σ.arrs "graph.transpose").length = n * n ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.outdegree").length = n ∧
        (σ.arrs "graph.indegree").length = n ∧
        (σ.arrs "market.buyerLocal").length = n ∧
        (σ.arrs "market.goodLocal").length = n ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.buyerPrefix").length = n + 1 ∧
        (σ.arrs "market.goodPrefix").length = n + 1 ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ ∧
        s.FlatDescriptorLengths G σ ∧
        (σ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      (s.readGraphAndEmitMarket (n := n))
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      ((12 * (n * n) + 6) +
        (2 + (((((graphMarketTablesCost s n +
          (12 * (n * n) + 10)) + 3) +
          (((s.marketVertexUniformCost G + 4) * n + 6) +
            (22 * s.balancingGoodsCount G + 22 +
              5 * (12 * s.marketSize G + 6)))) + 4) +
          expansionCost (s.marketSize G)) +
          (((4 * MarketNumericDecision.marketDecision.height + 28) +
            (20 + 2 * threeValueEntryBitBudget)) *
              (s.marketSize G * s.marketSize G) +
            80 * (s.marketSize G).size + 64))) := by
  intro σ hσ
  rcases hσ with
    ⟨hgraphN, hgraphCount, hinp,
      hEdgesLength, hOriginalLength,
      hTransposeLength, hDegreeLength,
      hOutLength, hInLength,
      hBuyerLocalLength, hGoodLocalLength,
      hLocalLength, hPrefixLength,
      hBuyerPrefixLength, hGoodPrefixLength,
      hScratch, hGlobalLengths,
      hFlatLengths, hTagLength⟩
  obtain ⟨υ, hrRead, hedges,
      hinpυ, houtRead⟩ :=
    (readGraphEdges_spec G tail B
      (by omega) (by omega)) σ
      ⟨hEdgesLength, hgraphCount, hinp⟩
  have hgraphNυ : υ.vars "graph.n" = n := by
    rw [hrRead.frame_var "graph.n" (by decide)]
    exact hgraphN
  have hgraphEval : (Expr.var "graph.n").evalB B υ =
      some n := by
    simpa only [hgraphNυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.n")
        (by simpa only [hgraphNυ] using
          (by omega : n < B)))
  let θ := υ.setVar "market.count" n
  have hrCount : Run B
      (.assign "market.count" (.var "graph.n"))
      υ θ 2 := by
    simpa [θ, Expr.size] using (Run.assign hgraphEval)
  have hArrayLength (a : String) :
      (θ.arrs a).length = (σ.arrs a).length :=
    MarketArrayLengthFrame.Run.array_length (hrRead.seq hrCount) a
  have hready : s.GraphMarketReadyInput G θ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [θ, Env.setVar] using hgraphNυ
    · simpa [θ, Env.setVar] using hedges
    · exact (hArrayLength "graph.original").trans hOriginalLength
    · exact (hArrayLength "graph.transpose").trans hTransposeLength
    · exact (hArrayLength "graph.degree").trans hDegreeLength
    · exact (hArrayLength "graph.outdegree").trans hOutLength
    · exact (hArrayLength "graph.indegree").trans hInLength
    · exact (hArrayLength "market.buyerLocal").trans hBuyerLocalLength
    · exact (hArrayLength "market.goodLocal").trans hGoodLocalLength
    · exact (hArrayLength "market.local").trans hLocalLength
    · exact (hArrayLength "market.prefix").trans hPrefixLength
    · exact (hArrayLength "market.buyerPrefix").trans hBuyerPrefixLength
    · exact (hArrayLength "market.goodPrefix").trans hGoodPrefixLength
    · simp [θ, Env.setVar]
  have hscratchθ : s.MarketScratchCapacities G θ :=
    s.MarketScratchCapacities_of_run G
      (hrRead.seq hrCount) hScratch
  have hglobalθ : s.MarketGlobalArrayLengths G θ := by
    rcases hGlobalLengths with ⟨hbk, hbo, hbt, hgk, hgo⟩
    exact ⟨(hArrayLength "market.short.buyerKind").trans hbk,
      (hArrayLength "market.short.buyerOwner").trans hbo,
      (hArrayLength "market.short.buyerTarget").trans hbt,
      (hArrayLength "market.short.goodKind").trans hgk,
      (hArrayLength "market.short.goodOwner").trans hgo⟩
  have hflatθ : s.FlatDescriptorLengths G θ := by
    rcases hFlatLengths with ⟨hbk, hbo, hbt, hgk, hgo⟩
    exact ⟨(hArrayLength "cells.buyer.kind").trans hbk,
      (hArrayLength "cells.buyer.owner").trans hbo,
      (hArrayLength "cells.buyer.target").trans hbt,
      (hArrayLength "cells.good.kind").trans hgk,
      (hArrayLength "cells.good.owner").trans hgo⟩
  have htagθ : (θ.arrs "market.tags").length =
      s.marketSize G * s.marketSize G :=
    (hArrayLength "market.tags").trans hTagLength
  obtain ⟨τ, hrMarket, houtMarket⟩ :=
    (s.graphToMarketWord_spec_closed G hG B
      hGraphB hB6 hUniform hmarketB
      hmarketSquareB hwireTwo) θ
      ⟨hready, hscratchθ, hglobalθ,
        hflatθ, htagθ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa only [readGraphAndEmitMarket, Nat.add_assoc] using
      hrRead.seq (hrCount.seq hrMarket)
  · have hVertex : ¬ (s.uniformMarketVertexBody (n := n)).reads := by
      unfold uniformMarketVertexBody
      split
      · change ¬ claimThreeReleaseScale.writeAndCopyVertex.reads
        decide
      · simp [Com.reads]
    have hPrepare : ¬ s.prepareMarketMemory.reads := by
      change ¬ claimThreeReleaseScale.prepareMarketMemory.reads
      decide
    have hCommit : ¬ commitBuiltMarketFields.reads := by decide
    have hExpand : ¬ expandMarketDescriptors.reads := by decide
    have hLiteral (bits : List Bool) : ¬ (emitLiteralBits bits).reads := by
      induction bits with
      | nil => simp [emitLiteralBits]
      | cons _ _ ih => simpa [emitLiteralBits, Com.reads] using ih
    have hBuildTags : ¬ buildMarketTagArray.reads := by decide
    have hHeader : ¬ NatHeaderWriterRAM.emitNatHeader.reads := by decide
    have hEmit : ¬ buildAndEmitMarketWord.reads := by
      simp [buildAndEmitMarketWord, emitMarketWord, hBuildTags, hHeader,
        MarketTagTableWriterRAM.emitTagPrefix, MarketTagTableWriterRAM.emitTagStep,
        ThreeValueBitEmitterRAM.emitEntry, emitZeroEntry, emitHalfEntry,
        emitOneEntry, Com.reads, hLiteral]
    have hMarket : ¬ (s.graphToMarketWord (n := n)).reads := by
      simp [graphToMarketWord, produceMarketDescriptors, buildAndCommitMarketFields,
        buildFiveMarketFields, marketVertexBody, Com.reads, hPrepare, hVertex, hCommit, hExpand, hEmit]
    rw [hrMarket.frame_inp hMarket]
    rw [hrCount.frame_inp (by decide)]
    exact hinpυ
  · rw [houtMarket]
    rw [hrCount.out_eq (by decide)]
    exact congrArg
      (fun out => out ++ bitWords
        (FairDivision.FE.rationalInstanceBits
          (s.marketValueFinOffset G hG)))
      houtRead

end ThresholdMarketScale
end FairDivision.FE.Hardness
