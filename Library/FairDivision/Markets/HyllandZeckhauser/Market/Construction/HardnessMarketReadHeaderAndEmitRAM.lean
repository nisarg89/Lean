import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGraphWordHeaderRAM
import Mathlib.Tactic

/-!
# Fixed numeric graph-word reader and market emitter

The input is a vertex-count word followed by the dense adjacency words.
The header reader sets both graph registers, the edge reader fills the
preallocated adjacency array, and the market writer emits the exact FE
instance word. The source is staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open MarketArrayLengthFrame

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open LiteralBitEmitterRAM
open GraphWordHeaderRAM

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- All physical arrays needed by the fixed graph-to-market program. -/
def GraphWordWorkspace (σ : Env) : Prop :=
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
    s.marketSize G * s.marketSize G

def readHeaderGraphAndEmitMarket : Com :=
  .seq readGraphWordHeader (s.readGraphAndEmitMarket (n := n))

/-- The explicit cost of the already written edge reader and emitter. -/
def readGraphEmitCost : ℕ :=
  (12 * (n * n) + 6) +
    (2 + (((((graphMarketTablesCost s n +
      (12 * (n * n) + 10)) + 3) +
      (((s.marketVertexUniformCost G + 4) * n + 6) +
        (22 * s.balancingGoodsCount G + 22 +
          5 * (12 * s.marketSize G + 6)))) + 4) +
      expansionCost (s.marketSize G)) +
      (((4 * MarketNumericDecision.marketDecision.height + 28) +
        (20 + 2 * threeValueEntryBitBudget)) *
          (s.marketSize G * s.marketSize G) +
        80 * (s.marketSize G).size + 64))

theorem readHeaderGraphAndEmitMarket_spec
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
        σ.inp = n :: graphEdgeWords G ++ tail ∧
        s.GraphWordWorkspace G σ)
      (s.readHeaderGraphAndEmitMarket (n := n))
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (5 + s.readGraphEmitCost G) := by
  intro σ ⟨hin, hstorage⟩
  obtain ⟨υ, hrHeader, hn, hcount, hinυ,
      harr, hout⟩ :=
    readGraphWordHeader_run n B
      (by omega) (by omega)
      (graphEdgeWords G ++ tail) σ hin
  rcases hstorage with
    ⟨hEdges, hOriginal, hTranspose, hDegree,
      hOutdegree, hIndegree, hBuyerLocal,
      hGoodLocal, hLocal, hPrefix,
      hBuyerPrefix, hGoodPrefix,
      hScratch, hGlobal, hFlat, hTags⟩
  have hlen (a : String) (k : ℕ)
      (ha : (σ.arrs a).length = k) :
      (υ.arrs a).length = k := by
    rw [harr]
    exact ha
  have hScratchυ : s.MarketScratchCapacities G υ :=
    s.MarketScratchCapacities_of_run G
      hrHeader hScratch
  have hGlobalυ : s.MarketGlobalArrayLengths G υ := by
    rcases hGlobal with ⟨hbk, hbo, hbt, hgk, hgo⟩
    exact ⟨hlen _ _ hbk, hlen _ _ hbo,
      hlen _ _ hbt, hlen _ _ hgk, hlen _ _ hgo⟩
  have hFlatυ : s.FlatDescriptorLengths G υ := by
    rcases hFlat with ⟨hbk, hbo, hbt, hgk, hgo⟩
    exact ⟨hlen _ _ hbk, hlen _ _ hbo,
      hlen _ _ hbt, hlen _ _ hgk, hlen _ _ hgo⟩
  have hEmit : Spec B
      (fun ρ =>
        ρ.vars "graph.n" = n ∧
        ρ.vars "graph.count" = n * n ∧
        ρ.inp = graphEdgeWords G ++ tail ∧
        (ρ.arrs "graph.edges").length = n * n ∧
        (ρ.arrs "graph.original").length = n * n ∧
        (ρ.arrs "graph.transpose").length = n * n ∧
        (ρ.arrs "graph.degree").length = n ∧
        (ρ.arrs "graph.outdegree").length = n ∧
        (ρ.arrs "graph.indegree").length = n ∧
        (ρ.arrs "market.buyerLocal").length = n ∧
        (ρ.arrs "market.goodLocal").length = n ∧
        (ρ.arrs "market.local").length = n ∧
        (ρ.arrs "market.prefix").length = n + 1 ∧
        (ρ.arrs "market.buyerPrefix").length = n + 1 ∧
        (ρ.arrs "market.goodPrefix").length = n + 1 ∧
        s.MarketScratchCapacities G ρ ∧
        s.MarketGlobalArrayLengths G ρ ∧
        s.FlatDescriptorLengths G ρ ∧
        (ρ.arrs "market.tags").length =
          s.marketSize G * s.marketSize G)
      (s.readGraphAndEmitMarket (n := n))
      (fun ρ τ =>
        τ.inp = tail ∧
        τ.out = ρ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (s.readGraphEmitCost G) := by
    simpa only [readGraphEmitCost] using
      (s.readGraphAndEmitMarket_spec G hG B
        hGraphB hB6 hUniform hmarketB
        hmarketSquareB hwireTwo tail)
  obtain ⟨τ, hrEmit, hinτ, houtτ⟩ := hEmit υ
    ⟨hn, hcount, hinυ,
      hlen _ _ hEdges, hlen _ _ hOriginal,
      hlen _ _ hTranspose, hlen _ _ hDegree,
      hlen _ _ hOutdegree, hlen _ _ hIndegree,
      hlen _ _ hBuyerLocal, hlen _ _ hGoodLocal,
      hlen _ _ hLocal, hlen _ _ hPrefix,
      hlen _ _ hBuyerPrefix, hlen _ _ hGoodPrefix,
      hScratchυ, hGlobalυ, hFlatυ,
      hlen _ _ hTags⟩
  refine ⟨τ, ?_, hinτ, ?_⟩
  · simpa only [readHeaderGraphAndEmitMarket]
      using hrHeader.seq hrEmit
  · simpa only [hout] using houtτ

end ThresholdMarketScale
end FairDivision.FE.Hardness
