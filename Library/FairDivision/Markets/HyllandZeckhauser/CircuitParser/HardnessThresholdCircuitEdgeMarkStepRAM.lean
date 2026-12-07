import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeMarker
import Lax808846Proofs.Reasoning

/-!
# One physical sparse-edge marker step

The fixed command reads a row-major edge position from the index
array, writes a one into that cell of the zeroed graph array, and
advances its cursor.  The source circuit determines only the data in
the index array, not this command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitEdgeMarkStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- A fixed word-RAM body for one sparse edge marker. -/
def markEdgeStep : Com :=
  .seq (.assign "edge.position"
    (.get "edge.indices" (.var "edge.i")))
    (.seq (.store "graph.edges"
      (.var "edge.position") (.lit 1))
      (.assign "edge.i"
        (.add (.var "edge.i") (.lit 1))))

/-- Exact state change and cost for one marker instruction body. -/
theorem markEdgeStep_run
    (B i p : ℕ) (σ : Env)
    (hB : 1 < B) (hiB : i + 1 < B)
    (hpB : p < B)
    (hi : σ.vars "edge.i" = i)
    (hindex : (σ.arrs "edge.indices")[i]? = some p)
    (hgraph : p < (σ.arrs "graph.edges").length) :
    ∃ τ, Run B markEdgeStep σ τ 10 ∧
      τ.arrs "graph.edges" =
        (σ.arrs "graph.edges").set p 1 ∧
      τ.arrs "edge.indices" = σ.arrs "edge.indices" ∧
      τ.vars "edge.i" = i + 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiEval :
      (Expr.var "edge.i").evalB B σ = some i := by
    simpa only [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "edge.i") (by omega : σ.vars "edge.i" < B))
  have hpEval :
      (Expr.get "edge.indices" (.var "edge.i")).evalB B σ = some p :=
    evalB_get hiEval hindex hpB
  let υ := σ.setVar "edge.position" p
  have hrLoad : Run B
      (.assign "edge.position"
        (.get "edge.indices" (.var "edge.i")))
      σ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hpEval)
  have hpVar : υ.vars "edge.position" = p := by
    simp [υ, Env.setVar]
  have hpStoreEval :
      (Expr.var "edge.position").evalB B υ = some p := by
    simpa only [hpVar] using
      (evalB_var (B := B) (σ := υ)
        (x := "edge.position") (by simpa only [hpVar] using hpB))
  have hOneEval : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  have hpGraphυ : p < (υ.arrs "graph.edges").length := by
    simpa [υ] using hgraph
  let θ := υ.setArr "graph.edges" p 1
  have hrStore : Run B
      (.store "graph.edges"
        (.var "edge.position") (.lit 1))
      υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.store hpStoreEval hOneEval hpGraphυ)
  have hiθ : θ.vars "edge.i" = i := by
    simpa [θ, υ, Env.setArr, Env.setVar] using hi
  have hiθEval : (Expr.var "edge.i").evalB B θ = some i := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "edge.i") (by simpa only [hiθ] using
          (show i < B by omega)))
  have hnext :
      (Expr.add (.var "edge.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiθEval
        (evalB_lit (by omega : 1 < B))
        hiB)
  let τ := θ.setVar "edge.i" (i + 1)
  have hrInc : Run B
      (.assign "edge.i"
        (.add (.var "edge.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [markEdgeStep, Nat.add_assoc] using
      (hrLoad.seq (hrStore.seq hrInc))
  · simp [τ, θ, υ, Env.setVar, Env.setArr]
  · simp [τ, θ, υ, Env.setVar, Env.setArr]
  · simp [τ, Env.setVar]
  · rfl
  · rfl

end CircuitEdgeMarkStepRAM
end FairDivision.FE.Hardness
