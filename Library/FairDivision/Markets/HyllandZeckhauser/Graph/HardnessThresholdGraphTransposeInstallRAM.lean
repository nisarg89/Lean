import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphOutDegreeSaveRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeLoopRAM
import Mathlib.Tactic

/-!
# Install the FE transposed dense array for the shared row scanner

After the original graph has been saved, this phase constructs the
transposed edge array and copies it into the scanner's working-array
name.  The copy preserves the transposed source as well.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphTransposeInstallRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphTransposeLoopRAM GraphArrayCopyLoopRAM

/-- Build the transpose and install it at `graph.edges`. -/
def installTranspose : Com :=
  .seq
    (.assign "graph.count"
      (.mul (.var "graph.n") (.var "graph.n")))
    (.seq transposeGraphEdges
      (.seq
        (.assign "copy.count"
          (.mul (.var "graph.n") (.var "graph.n")))
        (copyArray "graph.transpose" "graph.edges")))

theorem installTranspose_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (hB : n * n + n + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.transpose").length = n * n)
      installTranspose
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = transposedEdgeWords G ∧
        τ.arrs "graph.transpose" = transposedEdgeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (4 + (28 * (n * n) + 6) +
        4 + (12 * (n * n) + 6)) := by
  intro σ ⟨hn, hsrc, htransposeLen⟩
  have hnB : n < B := by omega
  have hnSqB : n * n < B := by omega
  have hnEval : (Expr.var "graph.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.n") (by simpa only [hn] using hnB))
  have hcountEval :
      (Expr.mul (.var "graph.n") (.var "graph.n")).evalB B σ =
        some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin hnEval hnEval
        (show Bop.mul.apply n n < B by
          simpa only [Bop.apply_mul] using hnSqB))
  let υ := σ.setVar "graph.count" (n * n)
  have hrCount : Run B
      (.assign "graph.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      σ υ 4 := by
    simpa [υ, Expr.size] using (Run.assign hcountEval)
  obtain ⟨θ, hrTranspose, htranspose,
      hsrcθ, hnθ, _, hinθ, houtθ⟩ :=
    (transposeGraphEdges_spec G B hB)
      υ ⟨by simpa [υ] using htransposeLen,
        by simpa [υ] using hsrc,
        by simpa [υ, Env.setVar] using hn,
        by simp [υ, Env.setVar]⟩
  have hnEvalθ : (Expr.var "graph.n").evalB B θ =
      some n := by
    simpa only [hnθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.n") (by simpa only [hnθ] using hnB))
  have hcountEvalθ :
      (Expr.mul (.var "graph.n") (.var "graph.n")).evalB B θ =
        some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin hnEvalθ hnEvalθ
        (show Bop.mul.apply n n < B by
          simpa only [Bop.apply_mul] using hnSqB))
  let ρ := θ.setVar "copy.count" (n * n)
  have hrCopyCount : Run B
      (.assign "copy.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      θ ρ 4 := by
    simpa [ρ, Expr.size] using (Run.assign hcountEvalθ)
  have hword : ∀ w ∈ transposedEdgeWords G, w < B := by
    intro w hw
    have hbound : w ≤ 1 := by
      exact graphEdgeWords_bound G.transpose w
        (by simpa [transposedEdgeWords] using hw)
    omega
  obtain ⟨τ, hrCopy, hedges, htransposeτ, _,
      hinτ, houtτ⟩ :=
    (copyArray_spec "graph.transpose" "graph.edges"
      (by decide) (transposedEdgeWords G) B
      (by simpa [transposedEdgeWords_length] using hnSqB)
      hword) ρ ⟨by
        have hlen := graphEdgeWords_length G
        simpa [ρ, hsrcθ, transposedEdgeWords_length] using hlen,
        by simpa [ρ] using htranspose,
        by simp [ρ, Env.setVar, transposedEdgeWords_length]⟩
  have hnτ : τ.vars "graph.n" = n := by
    rw [hrCopy.frame_var "graph.n" (by decide)]
    simpa [ρ, Env.setVar] using hnθ
  refine ⟨τ, ?_, hnτ, hedges,
    htransposeτ, ?_, ?_⟩
  · have hCost : 4 + ((28 * (n * n) + 6) + (4 + (12 * (transposedEdgeWords G).length + 6))) =
        4 + (28 * (n * n) + 6) + 4 + (12 * (n * n) + 6) := by
      rw [transposedEdgeWords_length]
      omega
    simpa only [installTranspose, hCost] using
      (hrCount.seq (hrTranspose.seq
        (hrCopyCount.seq hrCopy)))
  · exact hinτ.trans
      ((hrCopyCount.frame_inp (by decide)).trans
        (hinθ.trans (hrCount.frame_inp (by decide))))
  · exact houtτ.trans
      ((hrCopyCount.out_eq (by decide)).trans
        (houtθ.trans (hrCount.out_eq (by decide))))

end GraphTransposeInstallRAM
end FairDivision.FE.Hardness
