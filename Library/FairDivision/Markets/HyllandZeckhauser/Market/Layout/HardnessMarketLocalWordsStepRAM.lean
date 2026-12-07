import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalDegreesLoadRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalWordsStoreRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLocalWords
import Mathlib.Tactic

/-!
# One complete costed FE local-population vertex step

The step reads the two degree words, evaluates the fixed buyer and
good count expressions, stores both local populations, and advances.
Its two completed-prefix invariants are the inputs of the shared
market-block prefix scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalWordsStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix
open MarketLocalDegreesLoadRAM MarketLocalCountsAssignRAM
open MarketLocalWordsStoreRAM MarketLocalCountExpr
open ThresholdMarketScale (graphInDegreeWords_getD graphOutDegreeWords_getD)

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Read, calculate, store, advance. -/
def buildLocalWordsStep : Com :=
  .seq loadLocalDegrees
    (.seq (assignLocalCounts s) storeLocalWords)

include hG in
theorem buildLocalWordsStep_run
    (v : Fin n) (B : ℕ)
    (hnB : n < B) (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hbp : PrefixFilled
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      (σ.arrs "market.buyerLocal") v.val)
    (hgp : PrefixFilled
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      (σ.arrs "market.goodLocal") v.val) :
    ∃ τ, Run B (buildLocalWordsStep s) σ τ
      (6 + (2 + (buyerCountExpr s).size +
        (goodCountExpr s).size) + 10) ∧
      PrefixFilled
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G))
        (τ.arrs "market.buyerLocal") (v.val + 1) ∧
      PrefixFilled
        (s.goodLocalWords (n := n) (graphOutDegreeWords G))
        (τ.arrs "market.goodLocal") (v.val + 1) ∧
      τ.vars "market.v" = v.val + 1 ∧
      τ.arrs "graph.indegree" = graphInDegreeWords G ∧
      τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let h := (G.inNeighbors v).card
  let o := (G.outNeighbors v).card
  have hh2 : h ≤ 2 := hG.2.1 v
  have ho2 : o ≤ 2 := (hG.2.2 v).2
  obtain ⟨υ, hrLoad, hhυ, hoυ, hvυ,
      harrυ, hinυ, houtυ⟩ :=
    loadLocalDegrees_run G hG v B hnB hB3
      σ hv hin hout
  obtain ⟨θ, hrAssign, hbθ, hgθ, _, _,
      harrθ, hinθ, houtθ⟩ :=
    assignLocalCounts_run s B h o υ
      hhυ hoυ hh2 ho2 hUniform
  have hvθ : θ.vars "market.v" = v.val := by
    rw [hrAssign.frame_var "market.v" (by
      change "market.v" ∉ ["market.bcount", "market.gcount"]
      decide)]
    exact hvυ
  have hbpθ : PrefixFilled
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      (θ.arrs "market.buyerLocal") v.val := by
    rw [harrθ, harrυ]
    exact hbp
  have hgpθ : PrefixFilled
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      (θ.arrs "market.goodLocal") v.val := by
    rw [harrθ, harrυ]
    exact hgp
  have hbuyerValue :
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by
          simpa [s.buyerLocalWords_length] using v.isLt) =
      s.listedBuyersAt h o := by
    have hget := s.buyerLocalWords_getD
      (graphInDegreeWords G) (graphOutDegreeWords G) v
    rw [graphInDegreeWords_getD G v,
      graphOutDegreeWords_getD G v] at hget
    have hv' : v.val <
        (s.buyerLocalWords (n := n)
          (graphInDegreeWords G) (graphOutDegreeWords G)).length := by
      simpa [s.buyerLocalWords_length] using v.isLt
    rw [List.getD_eq_getElem
      (s.buyerLocalWords (n := n) (graphInDegreeWords G) (graphOutDegreeWords G)) 0 hv'] at hget
    exact hget
  have hgoodValue :
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by
          simpa [s.goodLocalWords_length] using v.isLt) =
      s.listedGoodsAt o := by
    have hget := s.goodLocalWords_getD
      (graphOutDegreeWords G) v
    rw [graphOutDegreeWords_getD G v] at hget
    have hv' : v.val <
        (s.goodLocalWords (n := n) (graphOutDegreeWords G)).length := by
      simpa [s.goodLocalWords_length] using v.isLt
    rw [List.getD_eq_getElem (s.goodLocalWords (n := n) (graphOutDegreeWords G)) 0 hv'] at hget
    exact hget
  have hbB :
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))[v.val]'(by
          simpa [s.buyerLocalWords_length] using v.isLt) < B := by
    rw [hbuyerValue]
    exact buyerCount_lt_bound s υ h o B
      hhυ hoυ hh2 ho2 hUniform
  have hgB :
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))[v.val]'(by
          simpa [s.goodLocalWords_length] using v.isLt) < B := by
    rw [hgoodValue]
    exact goodCount_lt_bound s υ h o B
      hoυ hh2 ho2 hUniform
  obtain ⟨τ, hrStore, hbpτ, hgpτ,
      hvτ, hinτ, houtτ⟩ :=
    storeLocalWords_run
      (s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G))
      (s.goodLocalWords (n := n) (graphOutDegreeWords G))
      n (s.buyerLocalWords_length _ _)
      (s.goodLocalWords_length _) v B hnB
      hbB hgB θ hvθ
      (by simpa only [hbuyerValue] using hbθ)
      (by simpa only [hgoodValue] using hgθ)
      hbpθ hgpθ
  have hr := hrLoad.seq (hrAssign.seq hrStore)
  refine ⟨τ, ?_, hbpτ, hgpτ,
    hvτ, ?_, ?_, ?_, ?_⟩
  · simpa [buildLocalWordsStep, Nat.add_assoc] using hr
  · rw [hrStore.frame_arr "graph.indegree" (by decide), harrθ, harrυ]
    exact hin
  · rw [hrStore.frame_arr "graph.outdegree" (by decide), harrθ, harrυ]
    exact hout
  · exact hinτ.trans (hinθ.trans hinυ)
  · exact houtτ.trans (houtθ.trans houtυ)

end MarketLocalWordsStepRAM
end FairDivision.FE.Hardness
