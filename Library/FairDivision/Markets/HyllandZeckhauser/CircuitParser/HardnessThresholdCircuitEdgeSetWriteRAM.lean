import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeIndexStepRAM
import Lax808846Proofs.Frame

/-!
# Register-setting wrapper for a physical gadget edge

The gate dispatcher supplies two arithmetic expressions for the edge
endpoints. This wrapper evaluates them and calls the same fixed
row-major store body for every gadget edge.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitEdgeSetWriteRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Set two endpoint registers, then append their row-major address. -/
def setAndWriteEdge (source target : Expr) : Com :=
  .seq (.assign "edge.source" source)
    (.seq (.assign "edge.target" target)
      CircuitEdgeIndexStepRAM.writeEdgeIndex)

/-- One endpoint pair is written with its exact expression-dependent cost. -/
theorem setAndWriteEdge_run
    (B N u v i : ℕ) (source target : Expr) (σ : Env)
    (hB : 1 < B) (hN : N < B)
    (hu : u < B) (hv : v < B)
    (hprod : N * u < B)
    (hposition : v + N * u < B)
    (hiB : i + 1 < B)
    (harray : i < (σ.arrs "edge.indices").length)
    (hNvar : σ.vars "graph.size" = N)
    (hiVar : σ.vars "edge.write" = i)
    (hsource : source.evalB B σ = some u)
    (htarget : target.evalB B
      (σ.setVar "edge.source" u) = some v) :
    ∃ τ, Run B (setAndWriteEdge source target) σ τ
        ((1 + source.size) + (1 + target.size) + 13) ∧
      τ.arrs "edge.indices" =
        (σ.arrs "edge.indices").set i (v + N * u) ∧
      τ.vars "edge.write" = i + 1 ∧
      τ.vars "graph.size" = N ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let υ := σ.setVar "edge.source" u
  have hrSource : Run B (.assign "edge.source" source)
      σ υ (1 + source.size) := by
    simpa [υ] using (Run.assign hsource)
  let θ := υ.setVar "edge.target" v
  have hrTarget : Run B (.assign "edge.target" target)
      υ θ (1 + target.size) := by
    simpa [θ, υ] using (Run.assign htarget)
  have harrayθ :
      i < (θ.arrs "edge.indices").length := by
    simpa [θ, υ] using harray
  have hNθ : θ.vars "graph.size" = N := by
    simpa [θ, υ, Env.setVar] using hNvar
  have huθ : θ.vars "edge.source" = u := by
    simp [θ, υ, Env.setVar]
  have hvθ : θ.vars "edge.target" = v := by
    simp [θ, Env.setVar]
  have hiθ : θ.vars "edge.write" = i := by
    simpa [θ, υ, Env.setVar] using hiVar
  obtain ⟨τ, hrEdge, harr, hiτ, hin, hout⟩ :=
    CircuitEdgeIndexStepRAM.writeEdgeIndex_run
      B N u v i θ hB hN hu hv hprod
      hposition hiB harrayθ hNθ huθ hvθ hiθ
  refine ⟨τ, ?_, ?_, hiτ, ?_, hin, hout⟩
  · simpa [setAndWriteEdge, Nat.add_assoc] using
      (hrSource.seq (hrTarget.seq hrEdge))
  · simpa [θ, υ] using harr
  · exact (hrEdge.frame_var "graph.size" (by decide)).trans hNθ

end CircuitEdgeSetWriteRAM
end FairDivision.FE.Hardness
