import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalWordsLoopRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketPrefixProducerRAM
import Mathlib.Tactic

/-!
# Costed source-vertex market block tables

The FE market serializer first computes the buyer and listed-good
populations at each graph vertex, then scans each population list to
materialize the two global block-start arrays.  The same scratch
arrays are deliberately reused across the two scans.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalWordsLoopRAM MarketBlockPrefixNamedRAM
open MarketBlockPrefixLoopRAM MarketBlockPrefixStepRAM
open GraphArrayCopyLoopRAM GraphArrayCopyStepRAM
open MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- All graph-derived block populations and both prefix tables. -/
def buildMarketBlockTables : Com :=
  .seq (buildLocalWords s)
    (.seq (buildBuyerPrefixes)
      (buildGoodPrefixes))

include hG in
theorem buildMarketBlockTables_spec
    (B : ℕ) (hnB : n + 1 < B) (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.indegree" = graphInDegreeWords G ∧
        σ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        (σ.arrs "market.buyerLocal").length = n ∧
        (σ.arrs "market.goodLocal").length = n ∧
        (σ.arrs "market.local").length = n ∧
        (σ.arrs "market.prefix").length = n + 1 ∧
        (σ.arrs "market.buyerPrefix").length = n + 1 ∧
        (σ.arrs "market.goodPrefix").length = n + 1 ∧
        σ.vars "market.count" = n)
      (s.buildMarketBlockTables)
      (fun σ τ =>
        τ.arrs "market.buyerLocal" =
          s.buyerLocalWords (n := n)
            (graphInDegreeWords G) (graphOutDegreeWords G) ∧
        τ.arrs "market.goodLocal" =
          s.goodLocalWords (n := n) (graphOutDegreeWords G) ∧
        τ.arrs "market.buyerPrefix" =
          s.buyerBlockPrefixWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.vars "market.count" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((6 + (2 + (buyerCountExpr s).size +
        (goodCountExpr s).size) + 14) * n + 6) +
        (2 + (12 * n + 6) + (16 * n + 11) +
          4 + (12 * (n + 1) + 6)) +
        (2 + (12 * n + 6) + (16 * n + 11) +
          4 + (12 * (n + 1) + 6))) := by
  intro σ ⟨hinσ, houtσ, hbuyerLenσ, hgoodLenσ,
    hscratchLenσ, hprefixLenσ, hbuyerPrefixLenσ,
    hgoodPrefixLenσ, hcountσ⟩
  obtain ⟨υ, hrLocal, hbuyerυ, hgoodυ,
    hinυ, houtυ, _, hinpυ, houtpυ⟩ :=
    (buildLocalWords_spec s G hG B
      (by omega) hB3 hUniform) σ
      ⟨hinσ, houtσ, hbuyerLenσ,
        hgoodLenσ, hcountσ⟩
  have hArrs : (buildLocalWords s).warrs = ["market.buyerLocal", "market.goodLocal"] := rfl
  have hVars : (buildLocalWords s).wvars = ["market.v", "market.indeg", "market.outdeg",
      "market.bcount", "market.gcount", "market.v"] := rfl
  have hscratchLenυ :
      (υ.arrs "market.local").length = n := by
    rw [hrLocal.frame_arr "market.local" (by rw [hArrs]; decide)]
    exact hscratchLenσ
  have hprefixLenυ :
      (υ.arrs "market.prefix").length = n + 1 := by
    rw [hrLocal.frame_arr "market.prefix" (by rw [hArrs]; decide)]
    exact hprefixLenσ
  have hbuyerPrefixLenυ :
      (υ.arrs "market.buyerPrefix").length = n + 1 := by
    rw [hrLocal.frame_arr "market.buyerPrefix" (by rw [hArrs]; decide)]
    exact hbuyerPrefixLenσ
  have hgoodPrefixLenυ :
      (υ.arrs "market.goodPrefix").length = n + 1 := by
    rw [hrLocal.frame_arr "market.goodPrefix" (by rw [hArrs]; decide)]
    exact hgoodPrefixLenσ
  have hcountυ : υ.vars "market.count" = n := by
    rw [hrLocal.frame_var "market.count" (by rw [hVars]; decide)]
    exact hcountσ
  obtain ⟨θ, hrBuyer, hbuyerPrefixθ,
    hscratchθ, hprefixθ, hcountθ,
    hinpθ, houtpθ⟩ :=
    (s.buildBuyerPrefixes_spec G B hnB hmarketB) υ
      ⟨hcountυ, hbuyerυ, hscratchLenυ,
        hprefixLenυ, hbuyerPrefixLenυ⟩
  have hgoodθ : θ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    rw [hrBuyer.frame_arr "market.goodLocal" (by decide)]
    exact hgoodυ
  have hgoodPrefixLenθ :
      (θ.arrs "market.goodPrefix").length = n + 1 := by
    rw [hrBuyer.frame_arr "market.goodPrefix" (by decide)]
    exact hgoodPrefixLenυ
  have hscratchLenθ :
      (θ.arrs "market.local").length = n := by
    rw [hscratchθ]
    exact s.buyerLocalWords_length _ _
  have hprefixLenθ :
      (θ.arrs "market.prefix").length = n + 1 := by
    rw [hprefixθ]
    exact s.buyerBlockPrefixWords_length G
  obtain ⟨τ, hrGood, hgoodPrefixτ,
    _, _, hcountτ, hinpτ, houtpτ⟩ :=
    (s.buildGoodPrefixes_spec G hG B hnB hmarketB) θ
      ⟨hcountθ, hgoodθ, hscratchLenθ,
        hprefixLenθ, hgoodPrefixLenθ⟩
  have hbuyerτ : τ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    rw [hrGood.frame_arr "market.buyerLocal" (by decide)]
    rw [hrBuyer.frame_arr "market.buyerLocal" (by decide)]
    exact hbuyerυ
  have hgoodτ : τ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    rw [hrGood.frame_arr "market.goodLocal" (by decide)]
    exact hgoodθ
  have hbuyerPrefixτ : τ.arrs "market.buyerPrefix" =
      s.buyerBlockPrefixWords G := by
    rw [hrGood.frame_arr "market.buyerPrefix" (by decide)]
    exact hbuyerPrefixθ
  have hinτ : τ.arrs "graph.indegree" =
      graphInDegreeWords G := by
    rw [hrGood.frame_arr "graph.indegree" (by decide)]
    rw [hrBuyer.frame_arr "graph.indegree" (by decide)]
    exact hinυ
  have houtτ : τ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hrGood.frame_arr "graph.outdegree" (by decide)]
    rw [hrBuyer.frame_arr "graph.outdegree" (by decide)]
    exact houtυ
  refine ⟨τ, ?_, hbuyerτ, hgoodτ,
    hbuyerPrefixτ, hgoodPrefixτ, hinτ, houtτ,
    hcountτ, ?_, ?_⟩
  · simpa [buildMarketBlockTables, Nat.add_assoc] using
      (hrLocal.seq (hrBuyer.seq hrGood))
  · exact hinpτ.trans (hinpθ.trans hinpυ)
  · exact houtpτ.trans (houtpθ.trans houtpυ)

end ThresholdMarketScale
end FairDivision.FE.Hardness
