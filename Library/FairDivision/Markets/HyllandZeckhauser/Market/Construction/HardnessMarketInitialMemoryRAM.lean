import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSizeFromPrefixRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalLoopInvariant
import Mathlib.Tactic

/-!
# Prepared graph tables to the market descriptor loop

The existing graph preprocessing program computes degree arrays and
buyer/good prefix arrays. This bridge loads the total market size from
the final buyer prefix and establishes the persistent memory invariant
for the five-field descriptor loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def MarketGlobalArrayLengths (σ : Env) : Prop :=
  (σ.arrs "market.short.buyerKind").length =
    (s.buyerKindBlocksWords G).length ∧
  (σ.arrs "market.short.buyerOwner").length =
    (s.buyerOwnerBlocksWords G).length ∧
  (σ.arrs "market.short.buyerTarget").length =
    (s.buyerTargetBlocksWords G).length ∧
  (σ.arrs "market.short.goodKind").length =
    (s.goodKindBlocksWords G).length ∧
  (σ.arrs "market.short.goodOwner").length =
    (s.goodOwnerBlocksWords G).length

def GraphMarketReadyInput (_s : ThresholdMarketScale) (σ : Env) : Prop :=
  σ.vars "graph.n" = n ∧
  σ.arrs "graph.edges" = graphEdgeWords G ∧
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
  σ.vars "market.count" = n

def prepareMarketMemory : Com :=
  .seq (s.prepareGraphMarketReady)
    (loadMarketSize)

include hG in
theorem prepareMarketMemory_spec
    (B : ℕ)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        s.GraphMarketReadyInput G σ ∧
        s.MarketScratchCapacities G σ ∧
        s.MarketGlobalArrayLengths G σ)
      (s.prepareMarketMemory)
      (fun _ τ =>
        s.MarketPersistentMemory G τ ∧
        s.MarketGlobalArrayLengths G τ)
      ((graphMarketTablesCost s n +
        (12 * (n * n) + 10)) + 3) := by
  intro σ ⟨hgraphPre, hscratch, hglobalLengths⟩
  obtain ⟨υ, hrGraph, hgraphN, hedges,
      _, houtDegree, hinDegree,
      hbuyerLocal, hgoodLocal,
      hbuyerPrefix, hgoodPrefix,
      hcount, _, _⟩ :=
    (s.prepareGraphMarketReady_spec G hG B
      hGraphB hB3 hUniform hmarketB)
      σ hgraphPre
  obtain ⟨τ, hrSize, hsize,
      hcountτ, harrτ, _, _⟩ :=
    s.loadMarketSize_run G B
      (by omega) hmarketB υ
      hcount hbuyerPrefix
  have hgraphNτ : τ.vars "graph.n" = n := by
    rw [hrSize.frame_var "graph.n" (by decide)]
    exact hgraphN
  have hscratchτ : s.MarketScratchCapacities G τ :=
    s.MarketScratchCapacities_of_run G
      (hrGraph.seq hrSize) hscratch
  have hglobalτ : s.MarketGlobalArrayLengths G τ := by
    rcases hglobalLengths with ⟨hbk, hbo, hbt, hgk, hgo⟩
    have hLength := MarketArrayLengthFrame.Run.array_length (hrGraph.seq hrSize)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hLength "market.short.buyerKind").trans hbk
    · exact (hLength "market.short.buyerOwner").trans hbo
    · exact (hLength "market.short.buyerTarget").trans hbt
    · exact (hLength "market.short.goodKind").trans hgk
    · exact (hLength "market.short.goodOwner").trans hgo
  have hmemory : s.MarketPersistentMemory G τ := by
    refine ⟨?_, ?_, ?_, hgraphNτ,
      ?_, ?_, ?_, ?_, hcountτ, hsize,
      hscratchτ⟩
    · rw [harrτ]
      exact hinDegree
    · rw [harrτ]
      exact houtDegree
    · rw [harrτ]
      exact hedges
    · rw [harrτ]
      simpa [buyerBlockPrefixWords]
        using hbuyerPrefix
    · rw [harrτ]
      exact hbuyerLocal
    · rw [harrτ]
      simpa [goodBlockPrefixWords]
        using hgoodPrefix
    · rw [harrτ]
      exact hgoodLocal
  exact ⟨τ,
    by simpa [prepareMarketMemory]
      using hrGraph.seq hrSize,
    hmemory, hglobalτ⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
