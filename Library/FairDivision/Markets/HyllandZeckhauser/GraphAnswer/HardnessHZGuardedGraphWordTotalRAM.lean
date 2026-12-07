import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphWordAcceptedRAM
import Mathlib.Tactic

/-!
# A single total graph-word HZ answer contract

The fixed command is independent of the decoded graph and of its
admissibility proof. It emits the exact threshold answer when the graph
promise holds, and the empty default otherwise. Workspace and numeric
bounds required by the accepted market branch remain explicit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphBackendRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM GraphWordAdmissibilityGuardRAM MarketLocalCountExpr

/-- The total public graph-word answer, with an empty default outside
the threshold-graph promise. -/
noncomputable def guardedThresholdAnswerWords
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (bits : List Bool) : List ℕ :=
  if G.IsAdmissible then
    bitWords (offsetHZToThresholdAnswerWord s
      (thresholdGraphBits G, bits))
  else []

set_option maxHeartbeats 1000000 in
/-- Both graph-promise branches use exactly the same physical RAM
program and one uniform source-time budget. -/
theorem guardedGraphWordHZAnswer_total_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)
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
    (hwGuard : GuardWorkspace G σ)
    (haccepted : ∀ hG : G.IsAdmissible,
      s.GraphWordWorkspace G σ ∧
      σ.arrs "hz.price.s" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.n" =
        List.replicate (s.marketSize G) 0 ∧
      σ.arrs "hz.price.d" =
        List.replicate (s.marketSize G) 0 ∧
      (σ.arrs "hz.highBases").length = n) :
    ∃ τ, Run B (guardedGraphWordHZAnswerRAM s)
        σ τ (readGraphWordAndCheckCost n +
          acceptedGraphHZBackendCost s G bits + 5) ∧
      τ.out = σ.out ++ guardedThresholdAnswerWords
        s G bits := by
  classical
  by_cases hG : G.IsAdmissible
  · obtain ⟨hw, hps, hpn, hpd, hbase⟩ :=
      haccepted hG
    obtain ⟨τ, hr, hout⟩ :=
      guardedGraphWordHZAnswer_accept_run
        s G hG B bits hbinaryB hGraphB
        hB3 hUniform hmarketB hmarketSquareB
        hparserB hB₀ hB₁ hB₂
        hlowerN hlowerD hscaleN hscaleD
        σ hinp hbounded hw hps hpn hpd hbase
    refine ⟨τ, hr, ?_⟩
    simpa only [guardedThresholdAnswerWords, hG, if_pos] using hout
  · obtain ⟨τ, hr, hout, _⟩ :=
      guardedGraphWordHZAnswer_reject_run
        s G hG B bits hbinaryB hGraphB
        hB3 σ hinp hwGuard
    refine ⟨τ, hr.mono (by omega), ?_⟩
    simpa only [guardedThresholdAnswerWords, hG, if_false, List.append_nil] using hout

end HZGuardedGraphBackendRAM
end FairDivision.FE.Hardness
