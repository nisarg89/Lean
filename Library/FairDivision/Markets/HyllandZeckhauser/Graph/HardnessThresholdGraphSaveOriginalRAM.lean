import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphInDegreeLoopRAM
import Mathlib.Tactic

/-!
# Preserve the FE source adjacency array before transposition

The reduction first saves its canonical dense edge array. Later phases
use the same fixed row scanner for both orientations while the saved
array remains available for ordered-neighbor lookup.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphSaveOriginalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphArrayCopyLoopRAM

/-- Set the copy count and save all `n²` words. -/
def saveOriginalEdges : Com :=
  .seq
    (.assign "copy.count"
      (.mul (.var "graph.n") (.var "graph.n")))
    (copyArray "graph.edges" "graph.original")

theorem saveOriginalEdges_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (hB : n * n + n + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.original").length = n * n)
      saveOriginalEdges
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (12 * (n * n) + 10) := by
  intro σ ⟨hn, hsrc, hlen⟩
  have hnB : n < B := by omega
  have hnEval : (Expr.var "graph.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.n") (by simpa only [hn] using hnB))
  have hnSqB : n * n < B := by omega
  have hcountEval :
      (Expr.mul (.var "graph.n") (.var "graph.n")).evalB B σ =
        some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin hnEval hnEval
        (show Bop.mul.apply n n < B by
          simpa only [Bop.apply_mul] using hnSqB))
  let υ := σ.setVar "copy.count" (n * n)
  have hrCount : Run B
      (.assign "copy.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      σ υ 4 := by
    simpa [υ, Expr.size] using (Run.assign hcountEval)
  have hword : ∀ w ∈ graphEdgeWords G, w < B := by
    intro w hw
    have hbit := graphEdgeWords_bound G w hw
    omega
  obtain ⟨τ, hrCopy, horiginal, hsrcτ, _, hinτ, houtτ⟩ :=
    (copyArray_spec "graph.edges" "graph.original"
      (by decide) (graphEdgeWords G) B
      (by simpa [graphEdgeWords_length] using hnSqB)
      hword) υ ⟨by simpa [υ, graphEdgeWords_length] using hlen,
        by simpa [υ] using hsrc,
        by simp [υ, Env.setVar, graphEdgeWords_length]⟩
  have hnυ : υ.vars "graph.n" = n := by
    simpa [υ, Env.setVar] using hn
  have hnτ : τ.vars "graph.n" = n := by
    rw [hrCopy.frame_var "graph.n" (by decide)]
    exact hnυ
  refine ⟨τ, ?_, hnτ, hsrcτ, horiginal, ?_, ?_⟩
  · have hCost : 4 + (12 * (graphEdgeWords G).length + 6) = 12 * (n * n) + 10 := by
      rw [graphEdgeWords_length]
      omega
    simpa [saveOriginalEdges, hCost] using hrCount.seq hrCopy
  · exact hinτ.trans (hrCount.frame_inp (by decide))
  · exact houtτ.trans (hrCount.out_eq (by decide))

end GraphSaveOriginalRAM
end FairDivision.FE.Hardness
