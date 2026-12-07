import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorProducerRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketFiveFlatFieldsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBuildAndEmitRAM
import Mathlib.Tactic

/-!
# Graph to the exact public FE market word

The graph preprocessor and descriptor producer are followed by the
existing rectangular field expander, numeric tag loop, and public
bitstream emitter.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open LiteralBitEmitterRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def graphToMarketWord : Com :=
  .seq (s.produceMarketDescriptors (n := n))
    (.seq (.assign "market.count"
      (.mul (.var "market.size") (.var "market.size")))
      (.seq expandMarketDescriptors
        buildAndEmitMarketWord))

theorem graphToMarketWord_spec
    (B : ℕ)
    (hGraphB : n * n + n + 1 < B)
    (hB6 : 6 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hscale : s.wireMultiplicity < B)
    (hwire : ∀ v : Fin n,
      s.wireMultiplicity * (G.outNeighbors v).card < B)
    (hbuyerKind : ∀ w ∈ s.buyerKindWords G, w < B)
    (hbuyerOwner : ∀ w ∈ s.buyerOwnerWords G, w < B)
    (hbuyerTarget : ∀ w ∈ s.buyerTargetWords G, w < B)
    (hgoodKind : ∀ w ∈ s.goodKindWords G hG, w < B)
    (hgoodOwner : ∀ w ∈ s.goodOwnerWords G hG, w < B) :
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
  intro σ ⟨hgraph, hscratch, hglobal,
      hflatLengths, htagLength⟩
  obtain ⟨υ, hrDescriptors, hshort,
      _, hsizeυ⟩ :=
    (s.produceMarketDescriptors_spec G hG B
      hGraphB (by omega) hUniform hmarketB
      hscale hwire hbuyerKind hbuyerOwner
      hbuyerTarget hgoodKind hgoodOwner)
      σ ⟨hgraph, hscratch, hglobal⟩
  have hsizeEval : (Expr.var "market.size").evalB B υ =
      some (s.marketSize G) := by
    simpa only [hsizeυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.size")
        (by simpa only [hsizeυ] using hmarketB))
  have hproduct : (Expr.mul (.var "market.size")
      (.var "market.size")).evalB B υ =
        some (s.marketSize G * s.marketSize G) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hsizeEval hsizeEval hmarketSquareB)
  let θ := υ.setVar "market.count"
    (s.marketSize G * s.marketSize G)
  have hrCount : Run B
      (.assign "market.count"
        (.mul (.var "market.size") (.var "market.size")))
      υ θ 4 := by
    simpa [θ, Expr.size] using (Run.assign hproduct)
  have hshortθ : s.ShortDescriptorArrays G hG θ := by
    simpa [ShortDescriptorArrays, θ, Env.setVar]
      using hshort
  have hrThroughCount := hrDescriptors.seq hrCount
  have hflatLengthsθ : s.FlatDescriptorLengths G θ := by
    rcases hflatLengths with
      ⟨hbk, hbo, hbt, hgk, hgo⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (MarketArrayLengthFrame.Run.array_length hrThroughCount
        "cells.buyer.kind").trans hbk
    · exact (MarketArrayLengthFrame.Run.array_length hrThroughCount
        "cells.buyer.owner").trans hbo
    · exact (MarketArrayLengthFrame.Run.array_length hrThroughCount
        "cells.buyer.target").trans hbt
    · exact (MarketArrayLengthFrame.Run.array_length hrThroughCount
        "cells.good.kind").trans hgk
    · exact (MarketArrayLengthFrame.Run.array_length hrThroughCount
        "cells.good.owner").trans hgo
  have hsizeθ : θ.vars "market.size" =
      s.marketSize G := by
    simp [θ, Env.setVar, hsizeυ]
  have hcountθ : θ.vars "market.count" =
      s.marketSize G * s.marketSize G := by
    simp [θ, Env.setVar]
  obtain ⟨κ, hrExpand, hflat,
      _, hsizeκ, hcountκ,
      _, houtExpand⟩ :=
    (s.expandMarketDescriptors_spec G hG B
      hmarketSquareB hbuyerKind hbuyerOwner
      hbuyerTarget hgoodKind hgoodOwner)
      θ ⟨hshortθ, hflatLengthsθ,
        hsizeθ, hcountθ⟩
  have htagsκ : (κ.arrs "market.tags").length =
      s.marketSize G * s.marketSize G := by
    exact (MarketArrayLengthFrame.Run.array_length (hrThroughCount.seq hrExpand)
        "market.tags").trans htagLength
  obtain ⟨τ, hrEmit, houtEmit⟩ :=
    (s.buildAndEmitMarketWord_spec G hG B
      hB6 (by omega) hmarketSquareB)
      κ ⟨hflat, htagsκ, hcountκ, hsizeκ⟩
  refine ⟨τ, ?_, ?_⟩
  · have h := hrDescriptors.seq
      (hrCount.seq (hrExpand.seq hrEmit))
    simpa [graphToMarketWord,
      Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  · change τ.out = σ.out ++ bitWords (FairDivision.FE.rationalInstanceBits
      (s.marketValueFinOffset G hG))
    have hVertex : (s.uniformMarketVertexBody (n := n)).NoWrite := by
      unfold uniformMarketVertexBody
      split
      · change claimThreeReleaseScale.writeAndCopyVertex.NoWrite
        decide
      · exact Com.noWrite_skip
    have hPrepare : s.prepareMarketMemory.NoWrite := by
      change claimThreeReleaseScale.prepareMarketMemory.NoWrite
      decide
    have hCommit : commitBuiltMarketFields.NoWrite := by decide
    have hDescriptor : (s.produceMarketDescriptors (n := n)).NoWrite := by
      simp [produceMarketDescriptors, buildAndCommitMarketFields, buildFiveMarketFields,
        marketVertexBody, Com.NoWrite, hPrepare, hVertex, hCommit]
    rw [houtEmit, houtExpand, hrCount.out_eq (by decide), hrDescriptors.out_eq hDescriptor]

end ThresholdMarketScale
end FairDivision.FE.Hardness
