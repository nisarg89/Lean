import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeGuardSemantics
import Mathlib.Tactic

/-!
# Unrestricted degree-pair loads for one graph guard vertex

The graph preprocessor's incoming and outgoing degree arrays are
loaded into the two registers used by the fixed admissibility guard.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeGuardLoadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Load the two degree words at the current numbered source vertex. -/
def loadGuardDegrees : Com :=
  .seq
    (.assign "guard.indeg"
      (.get "graph.indegree" (.var "guard.i")))
    (.assign "guard.outdeg"
      (.get "graph.outdegree" (.var "guard.i")))

theorem loadGuardDegrees_run {n : ℕ}
    (G : ThresholdGraph n)
    (v : Fin n) (B : ℕ)
    (hnB : n < B)
    (σ : Env)
    (hv : σ.vars "guard.i" = v.val)
    (hin : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hout : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G) :
    ∃ τ, Run B loadGuardDegrees σ τ 6 ∧
      τ.vars "guard.indeg" = (G.inNeighbors v).card ∧
      τ.vars "guard.outdeg" = (G.outNeighbors v).card ∧
      τ.vars "guard.i" = v.val ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hidx : (Expr.var "guard.i").evalB B σ =
      some v.val := by
    simpa only [hv] using
      (evalB_var (B := B) (σ := σ)
        (x := "guard.i") (by simpa only [hv] using hvB))
  have hvIn : v.val < (graphInDegreeWords G).length := by
    simpa [graphInDegreeWords_length] using v.isLt
  have hgetIn : (σ.arrs "graph.indegree")[v.val]? =
      some (G.inNeighbors v).card := by
    rw [hin]
    rw [List.getElem?_eq_getElem hvIn]
    congr 1
    exact graphInDegreeWords_at G v
  have hInB : (G.inNeighbors v).card < B := by
    have hle : (G.inNeighbors v).card ≤ n := by
      calc
        (G.inNeighbors v).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  have hInEval :
      (Expr.get "graph.indegree" (.var "guard.i")).evalB B σ =
        some (G.inNeighbors v).card :=
    evalB_get hidx hgetIn hInB
  let υ := σ.setVar "guard.indeg"
    (G.inNeighbors v).card
  have hrIn : Run B
      (.assign "guard.indeg"
        (.get "graph.indegree" (.var "guard.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hInEval)
  have hvυ : υ.vars "guard.i" = v.val := by
    simpa [υ, Env.setVar] using hv
  have hidxυ : (Expr.var "guard.i").evalB B υ =
      some v.val := by
    simpa only [hvυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "guard.i") (by simpa only [hvυ] using hvB))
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
    have hle : (G.outNeighbors v).card ≤ n := by
      calc
        (G.outNeighbors v).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  have hOutEval :
      (Expr.get "graph.outdegree" (.var "guard.i")).evalB B υ =
        some (G.outNeighbors v).card :=
    evalB_get hidxυ hgetOut hOutB
  let τ := υ.setVar "guard.outdeg"
    (G.outNeighbors v).card
  have hrOut : Run B
      (.assign "guard.outdeg"
        (.get "graph.outdegree" (.var "guard.i")))
      υ τ 3 := by
    simpa [τ, Expr.size] using (Run.assign hOutEval)
  have hr := hrIn.seq hrOut
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loadGuardDegrees] using hr
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simp [τ, υ, Env.setVar, hv]
  · exact hr.frame_arrs_eqOn (by decide)
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

end GraphDegreeGuardLoadRAM
end FairDivision.FE.Hardness
