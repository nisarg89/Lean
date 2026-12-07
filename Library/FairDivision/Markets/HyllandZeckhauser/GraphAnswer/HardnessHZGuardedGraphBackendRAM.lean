import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordAdmissibilityGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZNoInnerLengthGraphAnswerRAM
import Mathlib.Tactic

/-!
# Fixed HZ answer backend after the reusable graph degree guard

The graph-word front end has already read the public graph and checked
the graph promise. Rejection produces an empty answer without entering
market-prefix or HZ allocation code. Acceptance enters the same fixed
market-prefix preparation and total answer decoder as the promised
path.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphBackendRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open HZGraphWordPreprocessorRAM ThresholdMarketScale

/-- The accepted graph has restored original edges and exact degree
arrays. Prepare market prefixes and decode the trailing answer. -/
def acceptedGraphHZBackend (s : ThresholdMarketScale) : Com :=
  .seq (.assign "market.count" (.var "graph.n"))
    (.seq (uniformPrepareGraphMarketReady s)
      (.seq (HZAnswerCountsFromPrefixRAM.loadHZAnswerCounts)
        (uniformTotalHZAnswerReductionRAM s)))

/-- The fixed total branch immediately after graph-degree checking. -/
def guardedGraphHZBackend (s : ThresholdMarketScale) : Com :=
  .ite (.lt (.lit 0) (.var "graph.admissible"))
    (acceptedGraphHZBackend s) .skip

/-- Failed graph promise returns the default empty output without
reading the HZ suffix or touching graph/market arrays. -/
theorem guardedGraphHZBackend_reject_run
    (s : ThresholdMarketScale) (B : ℕ)
    (hB : 1 < B) (σ : Env)
    (hflag : σ.vars "graph.admissible" = 0) :
    Run B (guardedGraphHZBackend s) σ σ 5 := by
  have hcond :
      (Cond.lt (.lit 0)
        (.var "graph.admissible")).evalB B σ =
          some false := by
    simpa [hflag] using
      (evalB_condLt
        (evalB_lit (by omega : 0 < B))
        (evalB_var (B := B) (σ := σ)
          (x := "graph.admissible")
          (by simpa [hflag] using
            (show 0 < B by omega))))
  have hr := Run.ite_false
    (c := acceptedGraphHZBackend s)
    hcond (Run.skip (B := B) (σ := σ))
  exact (show Run B (guardedGraphHZBackend s)
    σ σ 5 from (by simpa [guardedGraphHZBackend,
      Cond.size, Expr.size] using hr))

end HZGuardedGraphBackendRAM
end FairDivision.FE.Hardness
