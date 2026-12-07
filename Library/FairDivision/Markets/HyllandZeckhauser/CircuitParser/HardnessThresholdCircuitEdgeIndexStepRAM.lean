import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeArithmetic
import Lax808846Proofs.Reasoning

/-!
# One physical row-major edge-index write

A gate record sets the source and target vertex registers. This fixed
body calculates `target + N * source`, stores it into the sparse
position array, and advances the output cursor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitEdgeIndexStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Fixed three-command body for one directed edge. -/
def writeEdgeIndex : Com :=
  .seq (.assign "edge.position"
    (.add (.var "edge.target")
      (.mul (.var "graph.size") (.var "edge.source"))))
    (.seq (.store "edge.indices"
      (.var "edge.write") (.var "edge.position"))
      (.assign "edge.write"
        (.add (.var "edge.write") (.lit 1))))

/-- Exact cost and state change of one row-major index write. -/
theorem writeEdgeIndex_run
    (B N source target i : ℕ) (σ : Env)
    (hB : 1 < B)
    (hN : N < B)
    (hsource : source < B)
    (htarget : target < B)
    (hprod : N * source < B)
    (hposition : target + N * source < B)
    (hiB : i + 1 < B)
    (harray : i < (σ.arrs "edge.indices").length)
    (hNvar : σ.vars "graph.size" = N)
    (hsourceVar : σ.vars "edge.source" = source)
    (htargetVar : σ.vars "edge.target" = target)
    (hiVar : σ.vars "edge.write" = i) :
    ∃ τ, Run B writeEdgeIndex σ τ 13 ∧
      τ.arrs "edge.indices" =
        (σ.arrs "edge.indices").set i
          (target + N * source) ∧
      τ.vars "edge.write" = i + 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hNEval :
      (Expr.var "graph.size").evalB B σ = some N := by
    simpa only [hNvar] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.size") (by simpa only [hNvar] using hN))
  have hsourceEval :
      (Expr.var "edge.source").evalB B σ = some source := by
    simpa only [hsourceVar] using
      (evalB_var (B := B) (σ := σ)
        (x := "edge.source")
        (by simpa only [hsourceVar] using hsource))
  have htargetEval :
      (Expr.var "edge.target").evalB B σ = some target := by
    simpa only [htargetVar] using
      (evalB_var (B := B) (σ := σ)
        (x := "edge.target")
        (by simpa only [htargetVar] using htarget))
  have hprodEval :
      (Expr.mul (.var "graph.size")
        (.var "edge.source")).evalB B σ =
          some (N * source) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hNEval hsourceEval
        hprod)
  have hpositionEval :
      (Expr.add (.var "edge.target")
        (.mul (.var "graph.size")
          (.var "edge.source"))).evalB B σ =
            some (target + N * source) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) htargetEval hprodEval
        hposition)
  let υ := σ.setVar "edge.position"
    (target + N * source)
  have hrPosition : Run B
      (.assign "edge.position"
        (.add (.var "edge.target")
          (.mul (.var "graph.size")
            (.var "edge.source"))))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      (Run.assign hpositionEval)
  have hiυ : υ.vars "edge.write" = i := by
    simpa [υ, Env.setVar] using hiVar
  have hiEval :
      (Expr.var "edge.write").evalB B υ = some i := by
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "edge.write")
        (by simpa only [hiυ] using
          (show i < B by omega)))
  have hpositionυ : υ.vars "edge.position" =
      target + N * source := by
    simp [υ, Env.setVar]
  have hvalueEval :
      (Expr.var "edge.position").evalB B υ =
        some (target + N * source) := by
    simpa only [hpositionυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "edge.position")
        (by simpa only [hpositionυ] using hposition))
  have harrayυ :
      i < (υ.arrs "edge.indices").length := by
    simpa [υ] using harray
  let θ := υ.setArr "edge.indices" i
    (target + N * source)
  have hrStore : Run B
      (.store "edge.indices"
        (.var "edge.write") (.var "edge.position"))
      υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.store hiEval hvalueEval harrayυ)
  have hiθ : θ.vars "edge.write" = i := by
    simpa [θ, Env.setArr] using hiυ
  have hiθEval :
      (Expr.var "edge.write").evalB B θ = some i := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "edge.write")
        (by simpa only [hiθ] using
          (show i < B by omega)))
  have hnextEval :
      (Expr.add (.var "edge.write") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiθEval
        (evalB_lit (by omega : 1 < B))
        hiB)
  let τ := θ.setVar "edge.write" (i + 1)
  have hrInc : Run B
      (.assign "edge.write"
        (.add (.var "edge.write") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hnextEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [writeEdgeIndex, Nat.add_assoc] using
      (hrPosition.seq (hrStore.seq hrInc))
  · simp [τ, θ, υ, Env.setVar, Env.setArr]
  · simp [τ, Env.setVar]
  · rfl
  · rfl

end CircuitEdgeIndexStepRAM
end FairDivision.FE.Hardness
