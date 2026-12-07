import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountsAssignRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketNumericTotals
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Costed FE source-degree loads for one market vertex

The graph preprocessor's incoming and outgoing degree arrays are
loaded into the two registers used by the fixed local market-count
expressions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalDegreesLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Load the two degree words at the current numbered source vertex. -/
def loadLocalDegrees : Com :=
  .seq
    (.assign "market.indeg"
      (.get "graph.indegree" (.var "market.v")))
    (.assign "market.outdeg"
      (.get "graph.outdegree" (.var "market.v")))

theorem loadLocalDegrees_run {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n) (B : ℕ)
    (hnB : n < B) (hB3 : 3 < B)
    (σ : Env)
    (hv : σ.vars "market.v" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G) :
    ∃ τ, Run B loadLocalDegrees σ τ 6 ∧
      τ.vars "market.indeg" = (G.inNeighbors v).card ∧
      τ.vars "market.outdeg" = (G.outNeighbors v).card ∧
      τ.vars "market.v" = v.val ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hidx : (Expr.var "market.v").evalB B σ =
      some v.val := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.v") (by simpa only [hv] using hvB))
  have hvIn : v.val < (graphInDegreeWords G).length := by
    simpa [graphInDegreeWords_length] using v.isLt
  have hgetIn : (σ.arrs "graph.indegree")[v.val]? =
      some (G.inNeighbors v).card := by
    rw [hin]
    rw [List.getElem?_eq_getElem hvIn]
    congr 1
    exact graphInDegreeWords_at G v
  have hInB : (G.inNeighbors v).card < B := by
    have hle := hG.2.1 v
    omega
  have hInEval :
      (Expr.get "graph.indegree" (.var "market.v")).evalB B σ =
        some (G.inNeighbors v).card :=
    evalB_get hidx hgetIn hInB
  let υ := σ.setVar "market.indeg"
    (G.inNeighbors v).card
  have hrIn : Run B
      (.assign "market.indeg"
        (.get "graph.indegree" (.var "market.v")))
      σ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hInEval)
  have hvυ : υ.vars "market.v" = v.val := by
    simpa [υ, Env.setVar] using hv
  have hidxυ : (Expr.var "market.v").evalB B υ =
      some v.val := by
    simpa only [hvυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "market.v") (by simpa only [hvυ] using hvB))
  have hvOut : v.val < (graphOutDegreeWords G).length := by
    simpa [graphOutDegreeWords_length] using v.isLt
  have hgetOut : (υ.arrs "graph.outdegree")[v.val]? =
      some (G.outNeighbors v).card := by
    have harr : υ.arrs "graph.outdegree" =
        graphOutDegreeWords G := by
      simpa [υ] using hout
    rw [harr]
    rw [List.getElem?_eq_getElem hvOut]
    congr 1
    exact graphOutDegreeWords_at G v
  have hOutB : (G.outNeighbors v).card < B := by
    have hle := (hG.2.2 v).2
    omega
  have hOutEval :
      (Expr.get "graph.outdegree" (.var "market.v")).evalB B υ =
        some (G.outNeighbors v).card :=
    evalB_get hidxυ hgetOut hOutB
  let τ := υ.setVar "market.outdeg"
    (G.outNeighbors v).card
  have hrOut : Run B
      (.assign "market.outdeg"
        (.get "graph.outdegree" (.var "market.v")))
      υ τ 3 := by
    simpa [τ, Expr.size] using (Run.assign hOutEval)
  have hr := hrIn.seq hrOut
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loadLocalDegrees] using hr
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simp [τ, υ, Env.setVar, hv]
  · exact hr.frame_arrs_eqOn (by decide)
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

end MarketLocalDegreesLoadRAM
end FairDivision.FE.Hardness
