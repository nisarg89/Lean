import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedGraphBackendAcceptedRAM
import Mathlib.Tactic

/-!
# Total HZ answer default for degree-invalid public graph words

The same fixed program reads the public graph and runs the reusable
degree guard. For any decoded graph that violates the market promise,
it never enters market or HZ decoding and leaves its output empty.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphBackendRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM GraphWordAdmissibilityGuardRAM

/-- One fixed graph-word front end and guarded HZ answer backend. -/
def guardedGraphWordHZAnswerRAM
    (s : ThresholdMarketScale) : Com :=
  .seq readGraphWordAndCheck
    (guardedGraphHZBackend s)

/-- A failed degree promise produces the empty default on an
arbitrary framed HZ suffix. -/
theorem guardedGraphWordHZAnswer_reject_run
    {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)
    (hbad : ¬ G.IsAdmissible)
    (B : ℕ) (bits : List Bool)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B)
    (σ : Env)
    (hinp : σ.inp =
      bitWords (thresholdGraphBits G) ++
        (bits.length :: bitWords bits))
    (hw : GuardWorkspace G σ) :
    ∃ τ, Run B (guardedGraphWordHZAnswerRAM s)
        σ τ (readGraphWordAndCheckCost n + 5) ∧
      τ.out = σ.out ∧
      τ.inp = bits.length :: bitWords bits := by
  obtain ⟨υ, hrGraph, _, _, _, _, _,
      hflag, hinpυ, houtυ⟩ :=
    (readGraphWordAndCheck_spec G B
      (bits.length :: bitWords bits)
      hbinaryB hGraphB hB3) σ
      ⟨hinp, hw⟩
  have hflagZero : υ.vars "graph.admissible" = 0 := by
    simpa [hbad] using hflag
  have hrReject :=
    guardedGraphHZBackend_reject_run
      s B (by omega) υ hflagZero
  refine ⟨υ, ?_, houtυ, hinpυ⟩
  simpa [guardedGraphWordHZAnswerRAM] using
    hrGraph.seq hrReject

end HZGuardedGraphBackendRAM
end FairDivision.FE.Hardness
