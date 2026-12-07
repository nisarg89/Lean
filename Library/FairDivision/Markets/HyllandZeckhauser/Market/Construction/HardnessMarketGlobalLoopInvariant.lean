import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketUniformVertexBody
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketArrayLengthFrame
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalFieldSemanticBridge
import Mathlib.Tactic

/-!
# Persistent invariant for the five-field market loop

The loop cursor determines five completed global descriptor prefixes.
The graph words, numeric prefix arrays, market size, and physical
scratch capacities are persistent across the loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

def MarketScratchCapacities (σ : Env) : Prop :=
  (σ.arrs "descriptor.buyerKind").length = s.marketSize G ∧
  (σ.arrs "descriptor.buyerOwner").length = s.marketSize G ∧
  (σ.arrs "descriptor.buyerTarget").length = s.marketSize G ∧
  (σ.arrs "descriptor.goodKind").length = s.marketSize G ∧
  (σ.arrs "descriptor.goodOwner").length = s.marketSize G

def MarketPersistentMemory (σ : Env) : Prop :=
  σ.arrs "graph.indegree" = graphInDegreeWords G ∧
  σ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
  σ.arrs "graph.edges" = graphEdgeWords G ∧
  σ.vars "graph.n" = n ∧
  σ.arrs "market.buyerPrefix" = prefixWords
    (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G)) ∧
  σ.arrs "market.buyerLocal" =
    s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G) ∧
  σ.arrs "market.goodPrefix" = prefixWords
    (s.goodLocalWords (n := n) (graphOutDegreeWords G)) ∧
  σ.arrs "market.goodLocal" =
    s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
  σ.vars "market.count" = n ∧
  σ.vars "market.size" = s.marketSize G ∧
  s.MarketScratchCapacities G σ

def MarketFivePrefixes (σ : Env) : Prop :=
  PrefixFilled (s.buyerKindBlocksWords G)
    (σ.arrs "market.short.buyerKind")
    (prefixSum (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))
      (σ.vars "market.v")) ∧
  PrefixFilled (s.buyerOwnerBlocksWords G)
    (σ.arrs "market.short.buyerOwner")
    (prefixSum (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))
      (σ.vars "market.v")) ∧
  PrefixFilled (s.buyerTargetBlocksWords G)
    (σ.arrs "market.short.buyerTarget")
    (prefixSum (s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G))
      (σ.vars "market.v")) ∧
  PrefixFilled (s.goodKindBlocksWords G)
    (σ.arrs "market.short.goodKind")
    (prefixSum (s.goodLocalWords (n := n)
      (graphOutDegreeWords G))
      (σ.vars "market.v")) ∧
  PrefixFilled (s.goodOwnerBlocksWords G)
    (σ.arrs "market.short.goodOwner")
    (prefixSum (s.goodLocalWords (n := n)
      (graphOutDegreeWords G))
      (σ.vars "market.v"))

def MarketFiveLoopInvariant (σ : Env) : Prop :=
  s.MarketFivePrefixes G σ ∧
  σ.vars "market.v" ≤ n ∧
  s.MarketPersistentMemory G σ

theorem MarketScratchCapacities_of_run
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (hr : Run B c σ τ K)
    (hcap : s.MarketScratchCapacities G σ) :
    s.MarketScratchCapacities G τ := by
  rcases hcap with ⟨hbk, hbo, hbt, hgk, hgo⟩
  exact ⟨(MarketArrayLengthFrame.Run.array_length hr "descriptor.buyerKind").trans hbk,
    (MarketArrayLengthFrame.Run.array_length hr "descriptor.buyerOwner").trans hbo,
    (MarketArrayLengthFrame.Run.array_length hr "descriptor.buyerTarget").trans hbt,
    (MarketArrayLengthFrame.Run.array_length hr "descriptor.goodKind").trans hgk,
    (MarketArrayLengthFrame.Run.array_length hr "descriptor.goodOwner").trans hgo⟩

theorem MarketFivePrefixes_zero
    (σ : Env)
    (hbk : (σ.arrs "market.short.buyerKind").length =
      (s.buyerKindBlocksWords G).length)
    (hbo : (σ.arrs "market.short.buyerOwner").length =
      (s.buyerOwnerBlocksWords G).length)
    (hbt : (σ.arrs "market.short.buyerTarget").length =
      (s.buyerTargetBlocksWords G).length)
    (hgk : (σ.arrs "market.short.goodKind").length =
      (s.goodKindBlocksWords G).length)
    (hgo : (σ.arrs "market.short.goodOwner").length =
      (s.goodOwnerBlocksWords G).length) :
    s.MarketFivePrefixes G
      (σ.setVar "market.v" 0) := by
  simp only [MarketFivePrefixes, vars_setVar]
  simp only [if_pos, prefixSum_zero]
  exact ⟨PrefixFilled.zero _ _ (by simpa using hbk),
    PrefixFilled.zero _ _ (by simpa using hbo),
    PrefixFilled.zero _ _ (by simpa using hbt),
    PrefixFilled.zero _ _ (by simpa using hgk),
    PrefixFilled.zero _ _ (by simpa using hgo)⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
