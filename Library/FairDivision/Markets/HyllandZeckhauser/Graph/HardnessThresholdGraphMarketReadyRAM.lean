import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphToMarketTablesRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphRestoreOriginalRAM
import ArithmeticPrograms.RAM.SparseFixedArrayCapacity
import Mathlib.Tactic

/-!
# Graph and market block tables ready for wire scans

After graph degree and market prefix preparation, the original edge
array is restored to the working row-major graph array.  Fixed array
lengths let the restore pass use the same preallocated edge workspace.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphRestoreOriginalRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def prepareGraphMarketReady : Com :=
  .seq (s.prepareGraphMarketTables)
    restoreOriginalEdges

def graphMarketTablesCost (n : ℕ) : ℕ :=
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
        4 + (12 * (n + 1) + 6))))

include hG in
theorem prepareGraphMarketReady_spec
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
      (s.prepareGraphMarketReady)
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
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
      (graphMarketTablesCost s n +
        (12 * (n * n) + 10)) := by
  intro σ hpre
  have hlenEdges :
      (σ.arrs "graph.edges").length = n * n := by
    rw [hpre.2.1, graphEdgeWords_length]
  obtain ⟨υ, hrPrep, horiginal,
    houtDegree, hinDegree, hbuyerLocal,
    hgoodLocal, hbuyerPrefix,
    hgoodPrefix, hcount, hinPrep, houtPrep⟩ :=
    (s.prepareGraphMarketTables_spec G hG B
      hGraphB hB3 hUniform hmarketB) σ hpre
  have hnυ : υ.vars "graph.n" = n := by
    rw [hrPrep.frame_var "graph.n" (by
      change "graph.n" ∉ (claimThreeReleaseScale.prepareGraphMarketTables).wvars
      decide)]
    exact hpre.1
  have hlenυ : (υ.arrs "graph.edges").length =
      n * n := by
    rw [FairDivision.FE.sparseRun_array_length
      hrPrep "graph.edges"]
    exact hlenEdges
  obtain ⟨τ, hrRestore, hnτ,
    horiginalτ, hedgesτ,
    hinRestore, houtRestore⟩ :=
    (restoreOriginalEdges_spec G B hB3
      (by omega)) υ
      ⟨hnυ, horiginal, hlenυ⟩
  have houtDegreeτ : τ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hrRestore.frame_arr "graph.outdegree"
      (by decide)]
    exact houtDegree
  have hinDegreeτ : τ.arrs "graph.indegree" =
      graphInDegreeWords G := by
    rw [hrRestore.frame_arr "graph.indegree"
      (by decide)]
    exact hinDegree
  have hbuyerLocalτ : τ.arrs "market.buyerLocal" =
      s.buyerLocalWords (n := n)
        (graphInDegreeWords G) (graphOutDegreeWords G) := by
    rw [hrRestore.frame_arr "market.buyerLocal"
      (by decide)]
    exact hbuyerLocal
  have hgoodLocalτ : τ.arrs "market.goodLocal" =
      s.goodLocalWords (n := n) (graphOutDegreeWords G) := by
    rw [hrRestore.frame_arr "market.goodLocal"
      (by decide)]
    exact hgoodLocal
  have hbuyerPrefixτ :
      τ.arrs "market.buyerPrefix" =
        s.buyerBlockPrefixWords G := by
    rw [hrRestore.frame_arr "market.buyerPrefix"
      (by decide)]
    exact hbuyerPrefix
  have hgoodPrefixτ :
      τ.arrs "market.goodPrefix" =
        s.goodBlockPrefixWords G := by
    rw [hrRestore.frame_arr "market.goodPrefix"
      (by decide)]
    exact hgoodPrefix
  have hcountτ : τ.vars "market.count" = n := by
    rw [hrRestore.frame_var "market.count"
      (by decide)]
    exact hcount
  refine ⟨τ, ?_, hnτ, hedgesτ,
    horiginalτ, houtDegreeτ, hinDegreeτ,
    hbuyerLocalτ, hgoodLocalτ,
    hbuyerPrefixτ, hgoodPrefixτ,
    hcountτ, ?_, ?_⟩
  · simpa [prepareGraphMarketReady,
      graphMarketTablesCost, Nat.add_assoc]
      using hrPrep.seq hrRestore
  · exact hinRestore.trans hinPrep
  · exact houtRestore.trans houtPrep

end ThresholdMarketScale
end FairDivision.FE.Hardness
