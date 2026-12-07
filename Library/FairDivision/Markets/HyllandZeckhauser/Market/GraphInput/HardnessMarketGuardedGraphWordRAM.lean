import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordAdmissibilityGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketGuardedBackendRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketReadBitGraphAndEmitRAM
import Mathlib.Tactic

/-!
# A single graph-word market writer with an internal degree guard

The public graph word is read by the same total front end as the HZ
answer decoder. The front end computes the graph degree promise. Only
the positive branch enters the market writer; the negative branch
returns the public empty default. The source command contains no graph
or dimension literals.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM MarketLocalCountExpr
open GraphWordAdmissibilityGuardRAM

variable (s : ThresholdMarketScale)

/-- The market dispatch reads a full canonical dense graph word and
uses the reusable graph admissibility bit. -/
def guardedGraphMarketProgram : Com :=
  .seq readGraphWordAndCheck
    (.seq (.assign "market.count" (.var "graph.n"))
      s.guardedMarketBackend)

def guardedGraphMarketCost (n : ℕ) : ℕ :=
  readGraphWordAndCheckCost n + 2 +
    (4 + s.marketWriterPolynomialCost (n := n))

/-- The accepted branch writes exactly the market instance used in
Section 4, with the answer-frame suffix still unread. -/
theorem guardedGraphMarketProgram_accept_spec
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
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
        σ.inp = bitWords (thresholdGraphBits G) ++ tail ∧
        s.GraphWordWorkspace G σ)
      s.guardedGraphMarketProgram
      (fun σ τ =>
        τ.inp = tail ∧
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG)))
      (s.guardedGraphMarketCost n) := by
  intro σ ⟨hinσ, hwσ⟩
  have hguardWorkspace : GuardWorkspace G σ := by
    rcases hwσ with ⟨he, ho, ht, hd, hod, hid, _⟩
    exact ⟨he, ho, ht, hd, hod, hid⟩
  obtain ⟨υ, hrGuard, hnυ, hedgeυ,
      _, _, _, hflagυ, hinυ, houtυ⟩ :=
    (readGraphWordAndCheck_spec G B tail
      hbinaryB hGraphB (by omega)) σ
      ⟨hinσ, hguardWorkspace⟩
  let ρ := υ.setVar "market.count" n
  have hgraphEval :
      (Expr.var "graph.n").evalB B υ = some n := by
    have hv : υ.vars "graph.n" < B := by rw [hnυ]; omega
    simpa only [hnυ] using (evalB_var (B := B) (σ := υ) (x := "graph.n") hv)
  have hrCount : Run B
      (.assign "market.count" (.var "graph.n"))
      υ ρ 2 := by
    simpa [ρ, Expr.size] using Run.assign hgraphEval
  have hnρ : ρ.vars "graph.n" = n := by
    simpa [ρ, Env.setVar] using hnυ
  have hedgeρ : ρ.arrs "graph.edges" =
      graphEdgeWords G := by
    simpa [ρ, Env.setVar] using hedgeυ
  have hflagρ : ρ.vars "graph.admissible" = 1 := by
    simpa [ρ, Env.setVar, hG] using hflagυ
  have hcountρ : ρ.vars "market.count" = n := by
    simp [ρ, Env.setVar]
  have hwρ : s.GraphWordWorkspace G ρ :=
    s.GraphWordWorkspace_of_run G
      (hrGuard.seq hrCount) hwσ
  rcases hwρ with
    ⟨_, hOriginal, hTranspose, hDegree,
      hOut, hIn, hBuyerLocal, hGoodLocal,
      hLocal, hPrefix, hBuyerPrefix,
      hGoodPrefix, hScratch, hGlobal,
      hFlat, hTags⟩
  have hready : s.GraphMarketReadyInput G ρ :=
    ⟨hnρ, hedgeρ, hOriginal, hTranspose,
      hDegree, hOut, hIn, hBuyerLocal,
      hGoodLocal, hLocal, hPrefix,
      hBuyerPrefix, hGoodPrefix, hcountρ⟩
  obtain ⟨τ, hrMarket, houtτ⟩ :=
    (s.guardedMarketBackend_accept_spec
      G hG hGraphB hB6 hUniform hmarketB
      hmarketSquareB hwireTwo) ρ
      ⟨hflagρ, hready, hScratch,
        hGlobal, hFlat, hTags⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [guardedGraphMarketProgram,
      guardedGraphMarketCost, Nat.add_assoc] using
      (hrGuard.seq (hrCount.seq hrMarket))
  · have hNoRead : ¬ s.guardedMarketBackend.reads := by
      change ¬ claimThreeReleaseScale.guardedMarketBackend.reads
      have hDesc : ¬ (claimThreeReleaseScale.produceMarketDescriptors (n := 1)).reads := by
        decide
      have hExpand : ¬ expandMarketDescriptors.reads := by decide
      have hLiteral (bits : List Bool) : ¬ (emitLiteralBits bits).reads := by
        induction bits with
        | nil => simp [emitLiteralBits]
        | cons _ _ ih => simpa [emitLiteralBits, Com.reads] using ih
      have hTags : ¬ buildMarketTagArray.reads := by decide
      have hHeader : ¬ NatHeaderWriterRAM.emitNatHeader.reads := by decide
      have hEmit : ¬ buildAndEmitMarketWord.reads := by
        simp [buildAndEmitMarketWord, emitMarketWord, hTags, hHeader,
          MarketTagTableWriterRAM.emitTagPrefix, MarketTagTableWriterRAM.emitTagStep,
          ThreeValueBitEmitterRAM.emitEntry, emitZeroEntry, emitHalfEntry,
          emitOneEntry, Com.reads, hLiteral]
      simp [guardedMarketBackend, fixedMarketBackend, graphToMarketWord, Com.reads, hDesc,
        hExpand, hEmit]
    exact (hrMarket.frame_inp hNoRead).trans
      ((hrCount.frame_inp (by decide)).trans hinυ)
  · rw [houtτ]
    have houtρ : ρ.out = σ.out := by
      simpa [ρ, Env.setVar] using
        houtυ
    rw [houtρ]

/-- The degree-failing branch has a complete graph-word read but
emits no market word. It needs only the graph arrays. -/
theorem guardedGraphMarketProgram_reject_run
    {n B : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (tail : List ℕ)
    (σ : Env)
    (hinσ : σ.inp =
      bitWords (thresholdGraphBits G) ++ tail)
    (hwσ : GuardWorkspace G σ) :
    ∃ τ,
      Run B s.guardedGraphMarketProgram σ τ
        (readGraphWordAndCheckCost n + 2 + 5) ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  obtain ⟨υ, hrGuard, hnυ, _, _, _, _,
      hflagυ, hinυ, houtυ⟩ :=
    (readGraphWordAndCheck_spec G B tail
      hbinaryB hGraphB hB3) σ
      ⟨hinσ, hwσ⟩
  let ρ := υ.setVar "market.count" n
  have hgraphEval :
      (Expr.var "graph.n").evalB B υ = some n := by
    have hv : υ.vars "graph.n" < B := by rw [hnυ]; omega
    simpa only [hnυ] using (evalB_var (B := B) (σ := υ) (x := "graph.n") hv)
  have hrCount : Run B
      (.assign "market.count" (.var "graph.n"))
      υ ρ 2 := by
    simpa [ρ, Expr.size] using Run.assign hgraphEval
  have hflagρ : ρ.vars "graph.admissible" = 0 := by
    simpa [ρ, Env.setVar, hG] using hflagυ
  obtain ⟨τ, hrReject, rfl⟩ :=
    s.guardedMarketBackend_reject_run B
      (by omega) ρ hflagρ
  refine ⟨ρ, ?_, ?_, ?_⟩
  · simpa [guardedGraphMarketProgram,
      Nat.add_assoc] using
      (hrGuard.seq (hrCount.seq hrReject))
  · exact (hrCount.frame_inp (by decide)).trans hinυ
  · simpa [ρ, Env.setVar] using houtυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
