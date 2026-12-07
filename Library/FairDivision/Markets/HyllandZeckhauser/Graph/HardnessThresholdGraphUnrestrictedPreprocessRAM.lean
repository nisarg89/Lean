import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphSaveOriginalRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphOutDegreeUnrestrictedSaveRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeInstallRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphInDegreeUnrestrictedSaveRAM
import ArithmeticPrograms.RAM.RamArrayExtentInvariant
import Mathlib.Tactic

/-!
# Reusable graph preprocessing on arbitrary FE graph words

The fixed dense-graph program saves the original matrix, computes
outdegrees, transposes it, and computes indegrees. The proof works
without an admissibility promise, leaving exact degree arrays for a
subsequent fixed guard before market construction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphUnrestrictedPreprocessRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphSaveOriginalRAM GraphOutDegreeUnrestrictedSaveRAM
open GraphTransposeInstallRAM GraphInDegreeUnrestrictedSaveRAM

/-- The four source-graph preprocessing phases. -/
def preprocessGraph : Com :=
  .seq saveOriginalEdges
    (.seq saveOutDegrees
      (.seq installTranspose saveInDegrees))

theorem preprocessGraph_spec {n : ℕ}
    (G : ThresholdGraph n)
    (B : ℕ) (hB : n * n + n + 1 < B)
    (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.original").length = n * n ∧
        (σ.arrs "graph.transpose").length = n * n ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.outdegree").length = n ∧
        (σ.arrs "graph.indegree").length = n)
      preprocessGraph
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.arrs "graph.edges" = transposedEdgeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((12 * (n * n) + 10) +
        (2 + ((17 * n + 19) * n + 6) +
          2 + (12 * n + 6)) +
        (4 + (28 * (n * n) + 6) +
          4 + (12 * (n * n) + 6)) +
        (2 + ((17 * n + 19) * n + 6) +
          2 + (12 * n + 6))) := by
  intro σ ⟨hn, hsrc, hOriginalLen,
    hTransposeLen, hDegreeLen, hOutLen, hInLen⟩
  obtain ⟨υ, hrSave, hnυ, hsrcυ, hOriginal,
      hinυ, houtυ⟩ :=
    (saveOriginalEdges_spec G B hB) σ
      ⟨hn, hsrc, hOriginalLen⟩
  have hDegreeLenυ :
      (υ.arrs "graph.degree").length = n := by
    rw [hrSave.frame_arr "graph.degree" (by decide)]
    exact hDegreeLen
  have hOutLenυ :
      (υ.arrs "graph.outdegree").length = n := by
    rw [hrSave.frame_arr "graph.outdegree" (by decide)]
    exact hOutLen
  have hTransposeLenυ :
      (υ.arrs "graph.transpose").length = n * n := by
    rw [hrSave.frame_arr "graph.transpose" (by decide)]
    exact hTransposeLen
  have hInLenυ :
      (υ.arrs "graph.indegree").length = n := by
    rw [hrSave.frame_arr "graph.indegree" (by decide)]
    exact hInLen
  obtain ⟨θ, hrOut, hnθ, hsrcθ, hOut,
      hinθ, houtθ⟩ :=
    (saveOutDegrees_spec G B hB hB3) υ
      ⟨hnυ, hsrcυ, hDegreeLenυ, hOutLenυ⟩
  have hOriginalθ :
      θ.arrs "graph.original" = graphEdgeWords G := by
    rw [hrOut.frame_arr "graph.original" (by decide)]
    exact hOriginal
  have hTransposeLenθ :
      (θ.arrs "graph.transpose").length = n * n := by
    rw [hrOut.frame_arr "graph.transpose" (by decide)]
    exact hTransposeLenυ
  have hDegreeLenθ :
      (θ.arrs "graph.degree").length = n := by
    rw [FairDivision.Optimization.run_array_length hrOut "graph.degree"]
    exact hDegreeLenυ
  have hInLenθ :
      (θ.arrs "graph.indegree").length = n := by
    rw [hrOut.frame_arr "graph.indegree" (by decide)]
    exact hInLenυ
  obtain ⟨ρ, hrTranspose, hnρ, hEdgesρ,
      _, hinρ, houtρ⟩ :=
    (installTranspose_spec G B hB) θ
      ⟨hnθ, hsrcθ, hTransposeLenθ⟩
  have hOriginalρ :
      ρ.arrs "graph.original" = graphEdgeWords G := by
    rw [hrTranspose.frame_arr "graph.original" (by decide)]
    exact hOriginalθ
  have hOutρ :
      ρ.arrs "graph.outdegree" = graphOutDegreeWords G := by
    rw [hrTranspose.frame_arr "graph.outdegree" (by decide)]
    exact hOut
  have hDegreeLenρ :
      (ρ.arrs "graph.degree").length = n := by
    rw [hrTranspose.frame_arr "graph.degree" (by decide)]
    exact hDegreeLenθ
  have hInLenρ :
      (ρ.arrs "graph.indegree").length = n := by
    rw [hrTranspose.frame_arr "graph.indegree" (by decide)]
    exact hInLenθ
  obtain ⟨τ, hrIn, hnτ, hEdgesτ, hIn,
      hinτ, houtτ⟩ :=
    (saveInDegrees_spec G B hB hB3) ρ
      ⟨hnρ, hEdgesρ, hDegreeLenρ, hInLenρ⟩
  have hOriginalτ :
      τ.arrs "graph.original" = graphEdgeWords G := by
    rw [hrIn.frame_arr "graph.original" (by decide)]
    exact hOriginalρ
  have hOutτ :
      τ.arrs "graph.outdegree" = graphOutDegreeWords G := by
    rw [hrIn.frame_arr "graph.outdegree" (by decide)]
    exact hOutρ
  refine ⟨τ, ?_, hnτ, hOriginalτ,
    hOutτ, hIn, hEdgesτ, ?_, ?_⟩
  · simpa [preprocessGraph, Nat.add_assoc] using
      (hrSave.seq (hrOut.seq
        (hrTranspose.seq hrIn)))
  · exact hinτ.trans (hinρ.trans
      (hinθ.trans hinυ))
  · exact houtτ.trans (houtρ.trans
      (houtθ.trans houtυ))

end GraphUnrestrictedPreprocessRAM
end FairDivision.FE.Hardness
