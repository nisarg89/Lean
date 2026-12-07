import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordRejectRAM
import Mathlib.Tactic

/-!
# Promised positive branch of the guarded public graph-word answer

The graph guard is now inserted into the physical answer path. For an
admissible graph, the same fixed program accepts and emits the exact
threshold-answer word on every framed HZ answer bitstream.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphBackendRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM MarketLocalCountExpr GraphWordAdmissibilityGuardRAM

set_option maxHeartbeats 1500000 in
/-- Graph-word read, degree guard, market-prefix construction, and
all-word HZ answer decoding compose on the promised graph branch. -/
theorem guardedGraphWordHZAnswer_accept_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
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
    (hinp : σ.inp =
      bitWords (thresholdGraphBits G) ++
        (bits.length :: bitWords bits))
    (hbounded : σ.InpBounded B)
    (hw : s.GraphWordWorkspace G σ)
    (hps : σ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0)
    (hpn : σ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0)
    (hpd : σ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0)
    (hbase : (σ.arrs "hz.highBases").length = n) :
    ∃ τ, Run B (guardedGraphWordHZAnswerRAM s)
        σ τ (readGraphWordAndCheckCost n +
          acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = σ.out ++ bitWords
        (offsetHZToThresholdAnswerWord s
          (thresholdGraphBits G, bits)) := by
  have hwGuard : GuardWorkspace G σ := by
    exact ⟨hw.1, hw.2.1, hw.2.2.1,
      hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2.1⟩
  obtain ⟨υ, hrGraph, hnυ, hedgesυ,
      _, _, _, hflagυ, hinpυ, houtυ⟩ :=
    (readGraphWordAndCheck_spec G B
      (bits.length :: bitWords bits)
      hbinaryB hGraphB hB3) σ
      ⟨hinp, hwGuard⟩
  have hflagOne : υ.vars "graph.admissible" = 1 := by
    simpa [hG] using hflagυ
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrGraph hw
  have hboundedυ : υ.InpBounded B :=
    hrGraph.inpBounded hbounded
  have hpsυ : υ.arrs "hz.price.s" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrGraph.frame_arr "hz.price.s" (by decide)]
    exact hps
  have hpnυ : υ.arrs "hz.price.n" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrGraph.frame_arr "hz.price.n" (by decide)]
    exact hpn
  have hpdυ : υ.arrs "hz.price.d" =
      List.replicate (s.marketSize G) 0 := by
    rw [hrGraph.frame_arr "hz.price.d" (by decide)]
    exact hpd
  have hbaseυ : (υ.arrs "hz.highBases").length = n :=
    (MarketArrayLengthFrame.Run.array_length hrGraph "hz.highBases").trans hbase
  obtain ⟨τ, hrBackend, houtτ⟩ :=
    (guardedGraphHZBackend_accept_run
      s G hG B bits hGraphB hB3
      hUniform hmarketB hmarketSquareB
      hparserB hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD
      υ hflagOne)
      ⟨hnυ, hedgesυ, hwυ,
        hinpυ, hboundedυ, hpsυ,
        hpnυ, hpdυ, hbaseυ⟩
  refine ⟨τ, ?_, ?_⟩
  · exact (hrGraph.seq hrBackend).mono (by omega)
  · rw [houtτ, houtυ]

end HZGuardedGraphBackendRAM
end FairDivision.FE.Hardness
