import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphBackendRAM
import Mathlib.Tactic

/-!
# Accepted branch of the fixed graph-guarded HZ answer backend

Once the reusable graph guard has established admissibility, the
existing fixed market-prefix and HZ answer commands apply. This file
makes their exact physical handoff explicit, retaining the trailing
framed HZ answer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphBackendRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM ThresholdMarketScale
open HZAnswerCountsFromPrefixRAM MarketLocalCountExpr HZGraphWordPreprocessorRAM

/-- Cost of the post-guard accepted branch. -/
def acceptedGraphHZBackendCost
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (bits : List Bool) : ℕ :=
  2 + (graphMarketTablesCost s n +
    (12 * (n * n) + 10)) + 13 +
    (((11 * s.marketSize G + 9) +
      (19 * n + 6) + 24) +
      (500 * bits.length +
        500 * (s.marketSize G * s.marketSize G +
          s.marketSize G) + 100 +
        ((s.vertexInstructionBudget
          (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
        20))

set_option maxHeartbeats 1500000 in
private theorem acceptedGraphHZBackend_prepare
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hGraphB : n * n + n + 1 < B) (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB : s.marketSize G * s.marketSize G < B)
    (σ : Env) (hσ :
    σ.vars "graph.n" = n ∧
    σ.arrs "graph.edges" = graphEdgeWords G ∧
    s.GraphWordWorkspace G σ ∧
    σ.inp = bits.length :: bitWords bits ∧ σ.InpBounded B ∧
    σ.arrs "hz.price.s" = List.replicate (s.marketSize G) 0 ∧
    σ.arrs "hz.price.n" = List.replicate (s.marketSize G) 0 ∧
    σ.arrs "hz.price.d" = List.replicate (s.marketSize G) 0 ∧
    (σ.arrs "hz.highBases").length = n) :
    ∃ υ θ ρ : Env,
      Run B (.assign "market.count" (.var "graph.n")) σ υ 2 ∧
      Run B s.prepareGraphMarketReady υ θ (graphMarketTablesCost s n + (12 * (n * n) + 10)) ∧
      Run B loadHZAnswerCounts θ ρ 13 ∧
      ρ.out = σ.out ∧
      ρ.arrs "hz.price.s" = List.replicate (s.marketSize G) 0 ∧
      ρ.arrs "hz.price.n" = List.replicate (s.marketSize G) 0 ∧
      ρ.arrs "hz.price.d" = List.replicate (s.marketSize G) 0 ∧
      (ρ.arrs "hz.highBases").length = n ∧
      ρ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      ρ.arrs "market.goodPrefix" = s.goodBlockPrefixWords G ∧
      ρ.vars "hz.price.count" = s.marketSize G ∧
      ρ.vars "hz.base.count" = n ∧
      ρ.vars "answer.count" = n ∧
      ρ.vars "hz.alloc.count" = s.marketSize G * s.marketSize G ∧
      ρ.inp = bits.length :: bitWords bits ∧ ρ.InpBounded B := by
  rcases hσ with
    ⟨hn, hedges, hw, hinp, hbounded,
      hps, hpn, hpd, hbase⟩
  have hnEval : (Expr.var "graph.n").evalB B σ =
      some n := by
    have hnBound : σ.vars "graph.n" < B := by rw [hn]; omega
    simpa only [hn] using evalB_var hnBound
  let υ := σ.setVar "market.count" n
  have hrCount : Run B
      (.assign "market.count" (.var "graph.n"))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hnEval)
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrCount hw
  rcases hwυ with
    ⟨_, hOriginalLen, hTransposeLen,
      hDegreeLen, hOutLen, hInLen,
      hBuyerLocalLen, hGoodLocalLen,
      hLocalLen, hPrefixLen,
      hBuyerPrefixLen, hGoodPrefixLen,
      _, _, _, _⟩
  have hpreReady :
      υ.vars "graph.n" = n ∧
      υ.arrs "graph.edges" = graphEdgeWords G ∧
      (υ.arrs "graph.original").length = n * n ∧
      (υ.arrs "graph.transpose").length = n * n ∧
      (υ.arrs "graph.degree").length = n ∧
      (υ.arrs "graph.outdegree").length = n ∧
      (υ.arrs "graph.indegree").length = n ∧
      (υ.arrs "market.buyerLocal").length = n ∧
      (υ.arrs "market.goodLocal").length = n ∧
      (υ.arrs "market.local").length = n ∧
      (υ.arrs "market.prefix").length = n + 1 ∧
      (υ.arrs "market.buyerPrefix").length = n + 1 ∧
      (υ.arrs "market.goodPrefix").length = n + 1 ∧
      υ.vars "market.count" = n :=
    ⟨by simpa [υ, Env.setVar] using hn,
      by simpa [υ, Env.setVar] using hedges,
      hOriginalLen, hTransposeLen,
      hDegreeLen, hOutLen, hInLen,
      hBuyerLocalLen, hGoodLocalLen,
      hLocalLen, hPrefixLen,
      hBuyerPrefixLen, hGoodPrefixLen,
      by simp [υ, Env.setVar]⟩
  obtain ⟨θ, hrReady, hnθ, _, _,
      houtDegreeθ, _, _, _, hbuyerPrefixθ,
      hgoodPrefixθ, hcountθ, hinpθ, houtθ⟩ :=
    (s.prepareGraphMarketReady_spec G hG B
      hGraphB hB3 hUniform hmarketB) υ
      hpreReady
  obtain ⟨ρ, hrCounts, hpriceρ,
      hbaseCountρ, hanswerρ, hallocρ,
      harrρ, hinpρ, houtρ⟩ :=
    (loadHZAnswerCounts_spec s G B
      (by omega) hmarketB hmarketSquareB)
      θ ⟨hnθ, hcountθ, hbuyerPrefixθ⟩
  have hdegreeρ : ρ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [harrρ]
    exact houtDegreeθ
  have hgoodρ : ρ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G := by
    rw [harrρ]
    exact hgoodPrefixθ
  have hpsρ : ρ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [harrρ, hrReady.frame_arr "hz.price.s" (by
      change "hz.price.s" ∉ (claimThreeReleaseScale.prepareGraphMarketReady).warrs
      decide)]
    exact hps
  have hpnρ : ρ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [harrρ, hrReady.frame_arr "hz.price.n" (by
      change "hz.price.n" ∉ (claimThreeReleaseScale.prepareGraphMarketReady).warrs
      decide)]
    exact hpn
  have hpdρ : ρ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [harrρ, hrReady.frame_arr "hz.price.d" (by
      change "hz.price.d" ∉ (claimThreeReleaseScale.prepareGraphMarketReady).warrs
      decide)]
    exact hpd
  have hbaseArrayρ : (ρ.arrs "hz.highBases").length = n :=
    (MarketArrayLengthFrame.Run.array_length (hrReady.seq hrCounts) "hz.highBases").trans hbase
  have hinpρ : ρ.inp =
      bits.length :: bitWords bits := by
    rw [hinpρ, hinpθ,
      hrCount.frame_inp (by decide)]
    exact hinp
  have hboundedρ : ρ.InpBounded B :=
    (hrCount.seq (hrReady.seq hrCounts)).inpBounded hbounded
  have hout : ρ.out = σ.out := by
    rw [houtρ, houtθ, hrCount.out_eq (by decide)]
  exact ⟨υ, θ, ρ, hrCount, hrReady, hrCounts, hout, hpsρ, hpnρ, hpdρ, hbaseArrayρ,
    hdegreeρ, hgoodρ, hpriceρ, hbaseCountρ, hanswerρ, hallocρ, hinpρ, hboundedρ⟩

set_option maxHeartbeats 1500000 in
/-- The accepted graph branch produces the exact threshold answer
word even when the HZ answer bits are malformed; in that case the
existing total HZ parser supplies its default. -/
theorem acceptedGraphHZBackend_spec
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ :
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hlowerN : s.lowerEndpoint.num.natAbs < B)
    (hlowerD : s.lowerEndpoint.den < B)
    (hscaleN : (2 * (s.k : ℚ)).num.natAbs < B)
    (hscaleD : (2 * (s.k : ℚ)).den < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        s.GraphWordWorkspace G σ ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B ∧
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n)
      (acceptedGraphHZBackend s)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (offsetHZToThresholdAnswerWord s
            (thresholdGraphBits G, bits)))
      (acceptedGraphHZBackendCost s G bits) := by
  intro σ hσ
  obtain ⟨υ, θ, ρ, hrCount, hrReady, hrCounts, houtPrep, hpsρ, hpnρ, hpdρ, hbaseArrayρ,
    hdegreeρ, hgoodρ, hpriceρ, hbaseCountρ, hanswerρ, hallocρ, hinpρ, hboundedρ⟩ :=
    acceptedGraphHZBackend_prepare s G hG B bits hGraphB hB3 hUniform hmarketB hmarketSquareB σ hσ
  obtain ⟨τ, hrAnswer, houtAnswer⟩ :=
    (uniformTotalHZAnswerReductionRAM_spec
      s G hG B bits
      (by omega) (by omega)
      hmarketB hmarketSquareB
      hparserB hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD) ρ
      ⟨hpsρ, hpnρ, hpdρ, hbaseArrayρ,
        hdegreeρ, hgoodρ, hpriceρ,
        hbaseCountρ, hanswerρ, hallocρ,
        hinpρ, hboundedρ⟩
  refine ⟨τ, ?_, ?_⟩
  · unfold acceptedGraphHZBackend
    rw [uniformPrepareGraphMarketReady_eq s G hG]
    refine (hrCount.seq (hrReady.seq (hrCounts.seq hrAnswer))).mono ?_
    simp only [acceptedGraphHZBackendCost]
    omega
  · change τ.out = σ.out ++ bitWords
      (offsetHZToThresholdAnswerWord s (thresholdGraphBits G, bits))
    rw [houtAnswer, houtPrep]


/-- The positive guard branch adds only a constant condition test to
the exact accepted backend. -/
theorem guardedGraphHZBackend_accept_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (hUniform : uniformCountBound s ≤ B)
    (hmarketB : s.marketSize G < B)
    (hmarketSquareB :
      s.marketSize G * s.marketSize G < B)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ :
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hlowerN : s.lowerEndpoint.num.natAbs < B)
    (hlowerD : s.lowerEndpoint.den < B)
    (hscaleN : (2 * (s.k : ℚ)).num.natAbs < B)
    (hscaleD : (2 * (s.k : ℚ)).den < B)
    (σ : Env)
    (hflag : σ.vars "graph.admissible" = 1)
    (hpre :
      σ.vars "graph.n" = n ∧
      σ.arrs "graph.edges" = graphEdgeWords G ∧
      s.GraphWordWorkspace G σ ∧
      σ.inp = bits.length :: bitWords bits ∧
      σ.InpBounded B ∧
      σ.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (σ.arrs "hz.highBases").length = n) :
    ∃ τ, Run B (guardedGraphHZBackend s)
        σ τ (acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = σ.out ++ bitWords
        (offsetHZToThresholdAnswerWord s
          (thresholdGraphBits G, bits)) := by
  have hcond : (Cond.lt (.lit 0)
      (.var "graph.admissible")).evalB B σ =
        some true := by
    simpa [hflag] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := σ)
          (x := "graph.admissible")
          (by simpa [hflag] using
            (show 1 < B by omega))))
  obtain ⟨τ, hrBackend, hout⟩ :=
    (acceptedGraphHZBackend_spec s G hG B bits
      hGraphB hB3 hUniform hmarketB
      hmarketSquareB hparserB hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD) σ hpre
  refine ⟨τ, ?_, hout⟩
  exact (Run.ite_true (d := (.skip : Com))
    hcond hrBackend).mono (by
      simp [guardedGraphHZBackend,
        Cond.size, Expr.size]
      omega)

end HZGuardedGraphBackendRAM
end FairDivision.FE.Hardness
