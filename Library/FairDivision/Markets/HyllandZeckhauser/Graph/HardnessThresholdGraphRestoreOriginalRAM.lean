import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphWordArray
import Mathlib.Tactic

/-!
# Restore original graph edges before the wire-target scan

Graph preprocessing temporarily puts the transpose in the working edge
array to compute indegrees.  One counted copy restores the saved
original row-major graph before any ordered outgoing-neighbor scan.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphRestoreOriginalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphArrayCopyLoopRAM

def restoreOriginalEdges : Com :=
  .seq
    (.assign "copy.count"
      (.mul (.var "graph.n") (.var "graph.n")))
    (copyArray "graph.original" "graph.edges")

theorem restoreOriginalEdges_spec {n : ℕ}
    (G : ThresholdGraph n)
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.original" = graphEdgeWords G ∧
        (σ.arrs "graph.edges").length = n * n)
      restoreOriginalEdges
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (12 * (n * n) + 10) := by
  intro σ ⟨hn, horiginal, hlen⟩
  have hnB : n < B := by
    have hle : n ≤ n * n := Nat.le_mul_self n
    exact hle.trans_lt hNB
  have hvar : (Expr.var "graph.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.n")
        (by simpa only [hn] using hnB))
  have hprod :
      (Expr.mul (.var "graph.n")
        (.var "graph.n")).evalB B σ =
          some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := Bop.mul) hvar hvar hNB)
  let υ := σ.setVar "copy.count" (n * n)
  have hrCount : Run B
      (.assign "copy.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hprod
  have hword : ∀ w ∈ graphEdgeWords G, w < B := by
    intro w hw
    have := graphEdgeWords_bound G w hw
    omega
  obtain ⟨τ, hrCopy, hedges,
    horiginalτ, _, hinτ, houtτ⟩ :=
    (copyArray_spec "graph.original" "graph.edges"
      (by decide) (graphEdgeWords G) B
      (by simpa [graphEdgeWords_length] using hNB)
      hword) υ
      ⟨by simpa [υ, graphEdgeWords_length] using hlen,
        by simpa [υ] using horiginal,
        by simp [υ, Env.setVar,
          graphEdgeWords_length]⟩
  have hnτ : τ.vars "graph.n" = n := by
    rw [hrCopy.frame_var "graph.n" (by decide)]
    simpa [υ, Env.setVar] using hn
  refine ⟨τ, ?_, hnτ, horiginalτ,
    hedges, ?_, ?_⟩
  · have hclock :
        4 + (12 * (graphEdgeWords G).length + 6) =
          12 * (n * n) + 10 := by
      rw [graphEdgeWords_length]
      omega
    simpa only [restoreOriginalEdges, hclock]
      using hrCount.seq hrCopy
  · exact hinτ.trans (hrCount.frame_inp (by decide))
  · exact houtτ.trans (hrCount.out_eq (by decide))

end GraphRestoreOriginalRAM
end FairDivision.FE.Hardness
