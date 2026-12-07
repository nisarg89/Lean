import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadBitGraphAndEmitRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphMarketReadyRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerCountsFromPrefixRAM
import Mathlib.Tactic

/-!
# Fixed public-graph-word preprocessor for the HZ answer machine

The circuit gadget producer emits the public Boolean graph word, not an
internal graph array. This module reads that word, installs the dense edge
array, computes precisely the market prefixes used by the HZ answer
reduction, and loads all four answer-loop counts. The command has no source
graph literal. The following physical wrapper leaves the framed HZ answer
suffix for the fixed decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGraphWordPreprocessorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM
open GraphBitHeaderRAM GraphEdgeReadLoopRAM
open GraphPreprocessRAM GraphRestoreOriginalRAM
open MarketLocalDegreesLoadRAM MarketLocalCountsAssignRAM
open MarketLocalWordsStoreRAM MarketBlockPrefixNamedRAM
open HZAnswerCountsFromPrefixRAM
open ThresholdMarketScale

/-- A graph-independent realization of the market-table preparation
command. The market scale is a fixed parameter of the released program. -/
def uniformPrepareGraphMarketReady
    (s : ThresholdMarketScale) : Com :=
  .seq
    (.seq preprocessGraph
      (.seq
        (.seq (.assign "market.v" (.lit 0))
          (.while (.lt (.var "market.v")
              (.var "market.count"))
            (.seq loadLocalDegrees
              (.seq (assignLocalCounts s)
                storeLocalWords))))
        (.seq
          (buildNamedPrefixes
            "market.buyerLocal" "market.buyerPrefix")
          (buildNamedPrefixes
            "market.goodLocal" "market.goodPrefix"))))
    restoreOriginalEdges

theorem uniformPrepareGraphMarketReady_eq
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible) :
    uniformPrepareGraphMarketReady s =
      s.prepareGraphMarketReady := by
  rfl

/-- The complete fixed preprocessor. The input already begins at the
public graph word and ends with an untouched answer-frame suffix. -/
def readGraphWordAndPrepareHZ
    (s : ThresholdMarketScale) : Com :=
  .seq readBitGraphHeader
    (.seq readGraphEdges
      (.seq (.assign "market.count" (.var "graph.n"))
        (.seq (uniformPrepareGraphMarketReady s)
          loadHZAnswerCounts)))

set_option maxHeartbeats 1000000 in
/-- Canonical public graph words produce precisely the arrays and counts
required by the graph-independent HZ answer decoder. -/
theorem readGraphWordAndPrepareHZ_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (thresholdGraphBits G) ++ tail ∧
        s.GraphWordWorkspace G σ)
      (readGraphWordAndPrepareHZ s)
      (fun σ τ =>
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "hz.price.count" = s.marketSize G ∧
        τ.vars "hz.base.count" = n ∧
        τ.vars "answer.count" = n ∧
        τ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        (12 * (n * n) + 6) + 2 +
        (graphMarketTablesCost s n +
          (12 * (n * n) + 10)) + 13) := by
  intro σ ⟨hinσ, hwσ⟩
  have hprefix : σ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        (graphEdgeWords G ++ tail) := by
    rw [hinσ, graphInputWord_eq_header_append_edges]
    simp [List.append_assoc]
  obtain ⟨υ, hrHeader, hnυ, hcountυ,
    hinυ, houtυ⟩ :=
    readBitGraphHeader_spec n B
      (graphEdgeWords G ++ tail)
      hbinaryB hGraphB σ hprefix
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrHeader hwσ
  obtain ⟨θ, hrEdges, hedgesθ,
    hinθ, houtθ⟩ :=
    (readGraphEdges_spec G tail B
      (by omega) (by omega)) υ
      ⟨hwυ.1, hcountυ, hinυ⟩
  have hnθ : θ.vars "graph.n" = n := by
    rw [hrEdges.frame_var "graph.n" (by decide)]
    exact hnυ
  have hgraphEval :
      (Expr.var "graph.n").evalB B θ = some n := by
    simpa only [hnθ] using
      (evalB_var (B := B) (σ := θ) (x := "graph.n")
        (by simpa only [hnθ] using (show n < B by omega)))
  let ρ := θ.setVar "market.count" n
  have hrCount : Run B
      (.assign "market.count" (.var "graph.n"))
      θ ρ 2 := by
    simpa [ρ, Expr.size] using Run.assign hgraphEval
  have hnρ : ρ.vars "graph.n" = n := by
    simpa [ρ, Env.setVar] using hnθ
  have hedgeρ : ρ.arrs "graph.edges" =
      graphEdgeWords G := by
    simpa [ρ, Env.setVar] using hedgesθ
  have hcountρ : ρ.vars "market.count" = n := by
    simp [ρ, Env.setVar]
  have hwρ : s.GraphWordWorkspace G ρ :=
    s.GraphWordWorkspace_of_run G
      (hrHeader.seq (hrEdges.seq hrCount)) hwσ
  rcases hwρ with
    ⟨_, hOriginalLen, hTransposeLen,
      hDegreeLen, hOutLen, hInLen,
      hBuyerLocalLen, hGoodLocalLen,
      hLocalLen, hPrefixLen,
      hBuyerPrefixLen, hGoodPrefixLen,
      _, _, _, _⟩
  have hreadyPre :
      ρ.vars "graph.n" = n ∧
      ρ.arrs "graph.edges" = graphEdgeWords G ∧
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
      ρ.vars "market.count" = n :=
    ⟨hnρ, hedgeρ, hOriginalLen, hTransposeLen,
      hDegreeLen, hOutLen, hInLen,
      hBuyerLocalLen, hGoodLocalLen,
      hLocalLen, hPrefixLen,
      hBuyerPrefixLen, hGoodPrefixLen, hcountρ⟩
  obtain ⟨κ, hrReady, _, _, _, houtDegreeκ, _,
    _, _, hBuyerPrefixκ, hGoodPrefixκ,
    hcountκ, hinκ, houtκ⟩ :=
    (s.prepareGraphMarketReady_spec G hG B
      hGraphB hB3 hUniform hmarketB) ρ hreadyPre
  have hnκ : κ.vars "graph.n" = n := by
    have hFrame : "graph.n" ∉ s.prepareGraphMarketReady.wvars := by
      change "graph.n" ∉ claimThreeReleaseScale.prepareGraphMarketReady.wvars
      decide
    rw [hrReady.frame_var "graph.n" hFrame]
    exact hnρ
  obtain ⟨τ, hrCounts, hpriceτ, hbaseτ,
    hanswerτ, hallocτ, harrτ,
    hinτ, houtτ⟩ :=
    loadHZAnswerCounts_spec s G B
      (by omega) hmarketB hmarketSquareB κ
      ⟨hnκ, hcountκ, hBuyerPrefixκ⟩
  have hdegreeτ : τ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [harrτ]
    exact houtDegreeκ
  have hgoodτ : τ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G := by
    rw [harrτ]
    exact hGoodPrefixκ
  have htail : τ.inp = tail := by
    rw [hinτ, hinκ,
      hrCount.frame_inp (by decide)]
    exact hinθ
  have hout : τ.out = σ.out := by
    rw [houtτ, houtκ,
      hrCount.out_eq (by decide), houtθ]
    exact houtυ
  refine ⟨τ, ?_, hdegreeτ, hgoodτ,
    hpriceτ, hbaseτ, hanswerτ,
    hallocτ, htail, hout⟩
  · unfold readGraphWordAndPrepareHZ
    rw [uniformPrepareGraphMarketReady_eq s G hG]
    exact (hrHeader.seq (hrEdges.seq (hrCount.seq (hrReady.seq hrCounts)))).mono (by omega)

/-- Physical input has one outer length word. A second framed HZ word
remains after the graph, and is read by the subsequent answer decoder. -/
def physicalGraphWordAndPrepareHZ
    (s : ThresholdMarketScale) : Com :=
  .seq startInput (readGraphWordAndPrepareHZ s)

theorem physicalGraphWordAndPrepareHZ_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B) :
    let x := bitWords (thresholdGraphBits G) ++
      (bits.length :: bitWords bits)
    Spec B
      (fun σ =>
        σ.inp = x.length :: x ∧
        σ.InpBounded B ∧
        s.GraphWordWorkspace G σ)
      (physicalGraphWordAndPrepareHZ s)
      (fun σ τ =>
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "hz.price.count" = s.marketSize G ∧
        τ.vars "hz.base.count" = n ∧
        τ.vars "answer.count" = n ∧
        τ.vars "hz.alloc.count" =
          s.marketSize G * s.marketSize G ∧
        τ.inp = bits.length :: bitWords bits ∧
        τ.InpBounded B ∧ τ.out = σ.out)
      (3 + (((9 * (Nat.size n + 1) + 8) +
        (25 * Nat.size n + 22) + 2 + 4) +
        (12 * (n * n) + 6) + 2 +
        (graphMarketTablesCost s n +
          (12 * (n * n) + 10)) + 13)) := by
  dsimp only
  let x := bitWords (thresholdGraphBits G) ++
    (bits.length :: bitWords bits)
  have hn := hG.1
  have hSquarePos := Nat.mul_pos hn hn
  have hB3 : 3 < B := by omega
  intro σ ⟨hin, hbounded, hw⟩
  obtain ⟨υ, hrStart, hinυ, _, _, hboundedυ, _⟩ :=
    startInput_spec B x (by omega) σ
      ⟨hin, hbounded⟩
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrStart hw
  obtain ⟨τ, hrPrep, hdegree, hgood,
    hprice, hbase, hanswer, halloc,
    hinτ, houtτ⟩ :=
    (readGraphWordAndPrepareHZ_spec
      s G hG B (bits.length :: bitWords bits)
      hbinaryB hGraphB hB3
      hUniform hmarketB hmarketSquareB) υ
      ⟨by simpa [x] using hinυ, hwυ⟩
  refine ⟨τ, ?_, hdegree, hgood,
    hprice, hbase, hanswer, halloc,
    hinτ, hrPrep.inpBounded hboundedυ, ?_⟩
  · simpa [physicalGraphWordAndPrepareHZ,
      Nat.add_assoc] using hrStart.seq hrPrep
  · exact houtτ.trans (hrStart.out_eq (by decide))

end HZGraphWordPreprocessorRAM
end FairDivision.FE.Hardness
