import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphPreprocessRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketBlockTablesRAM
import Mathlib.Tactic

/-!
# Graph-to-market table preparation for FE Section 4

The source graph's dense Boolean adjacency words are saved and scanned
for both degree arrays.  The graph-derived buyer and good populations
and their global block starts are then constructed.  The original edge
array remains available for wire-target selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphPreprocessRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Two preparatory phases of the concrete market writer. -/
def prepareGraphMarketTables : Com :=
  .seq preprocessGraph (s.buildMarketBlockTables)

include hG in
theorem prepareGraphMarketTables_spec
    (B : ℕ) (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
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
        σ.vars "market.count" = n)
      (s.prepareGraphMarketTables)
      (fun σ τ =>
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.arrs "market.buyerLocal" =
          s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G) ∧
        τ.arrs "market.goodLocal" =
          s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
        τ.arrs "market.buyerPrefix" =
          s.buyerBlockPrefixWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "market.count" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((12 * (n * n) + 10) +
        (2 + ((17 * n + 19) * n + 6) +
          2 + (12 * n + 6)) +
        (4 + (28 * (n * n) + 6) +
          4 + (12 * (n * n) + 6)) +
        (2 + ((17 * n + 19) * n + 6) +
          2 + (12 * n + 6))) +
        (((6 + (2 + (buyerCountExpr s).size +
          (goodCountExpr s).size) + 14) * n + 6) +
          (2 + (12 * n + 6) + (16 * n + 11) +
            4 + (12 * (n + 1) + 6)) +
          (2 + (12 * n + 6) + (16 * n + 11) +
            4 + (12 * (n + 1) + 6)))) := by
  intro σ ⟨hnσ, hedgeσ, horiginalLenσ,
    htransposeLenσ, hdegreeLenσ, houtLenσ,
    hinLenσ, hbuyerLenσ, hgoodLenσ,
    hscratchLenσ, hprefixLenσ,
    hbuyerPrefixLenσ, hgoodPrefixLenσ,
    hcountσ⟩
  obtain ⟨υ, hrGraph, _, horiginalυ,
    houtυ, hinυ, _, hinpυ, houtpυ⟩ :=
    (preprocessGraph_spec G hG B hGraphB hB3) σ
      ⟨hnσ, hedgeσ, horiginalLenσ,
        htransposeLenσ, hdegreeLenσ,
        houtLenσ, hinLenσ⟩
  have hbuyerLenυ :
      (υ.arrs "market.buyerLocal").length = n := by
    rw [hrGraph.frame_arr "market.buyerLocal" (by decide)]
    exact hbuyerLenσ
  have hgoodLenυ :
      (υ.arrs "market.goodLocal").length = n := by
    rw [hrGraph.frame_arr "market.goodLocal" (by decide)]
    exact hgoodLenσ
  have hscratchLenυ :
      (υ.arrs "market.local").length = n := by
    rw [hrGraph.frame_arr "market.local" (by decide)]
    exact hscratchLenσ
  have hprefixLenυ :
      (υ.arrs "market.prefix").length = n + 1 := by
    rw [hrGraph.frame_arr "market.prefix" (by decide)]
    exact hprefixLenσ
  have hbuyerPrefixLenυ :
      (υ.arrs "market.buyerPrefix").length = n + 1 := by
    rw [hrGraph.frame_arr "market.buyerPrefix" (by decide)]
    exact hbuyerPrefixLenσ
  have hgoodPrefixLenυ :
      (υ.arrs "market.goodPrefix").length = n + 1 := by
    rw [hrGraph.frame_arr "market.goodPrefix" (by decide)]
    exact hgoodPrefixLenσ
  have hcountυ : υ.vars "market.count" = n := by
    rw [hrGraph.frame_var "market.count" (by decide)]
    exact hcountσ
  have hnB : n + 1 < B :=
    (Nat.add_le_add_right (Nat.le_add_left n (n * n)) 1).trans_lt hGraphB
  have hMarket := buildMarketBlockTables_spec s G hG B hnB hB3 hUniform hmarketB υ
    ⟨hinυ, houtυ, hbuyerLenυ, hgoodLenυ,
      hscratchLenυ, hprefixLenυ,
      hbuyerPrefixLenυ, hgoodPrefixLenυ, hcountυ⟩
  obtain ⟨τ, hrMarket, hbuyerτ, hgoodτ,
    hbuyerPrefixτ, hgoodPrefixτ, hinτ, houtτ,
    hcountτ, hinpτ, houtpτ⟩ := hMarket
  have horiginalτ : τ.arrs "graph.original" =
      graphEdgeWords G := by
    rw [hrMarket.frame_arr "graph.original" (by
      change "graph.original" ∉ ["market.buyerLocal", "market.goodLocal", "market.local",
        "market.prefix", "market.prefix", "market.buyerPrefix", "market.local",
        "market.prefix", "market.prefix", "market.goodPrefix"]
      decide)]
    exact horiginalυ
  refine ⟨τ, ?_, horiginalτ, houtτ, hinτ,
    hbuyerτ, hgoodτ, hbuyerPrefixτ,
    hgoodPrefixτ, hcountτ, ?_, ?_⟩
  · simpa only [prepareGraphMarketTables] using
      (hrGraph.seq hrMarket)
  · exact hinpτ.trans hinpυ
  · exact houtpτ.trans houtpυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
