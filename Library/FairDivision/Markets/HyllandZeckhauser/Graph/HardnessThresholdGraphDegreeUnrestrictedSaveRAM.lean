import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedAllRAM
import Algorithms.Complexity.WordPrograms.HardnessGraphArrayCopyLoopRAM
import Mathlib.Tactic

/-!
# Reusable degree-array save for any FE graph

The original fixed save command is unchanged. The all-row scan and
copy both run for any dense zero/one graph because every degree is at
most the vertex count, which fits the chosen graph-square word bound.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeUnrestrictedSaveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeUnrestrictedAllRAM GraphArrayCopyLoopRAM

/-- Scan all rows and save their degrees in `dst`. -/
def saveDegrees (dst : String) : Com :=
  .seq (.assign "graph.count" (.var "graph.n"))
    (.seq scanAllDegrees
      (.seq (.assign "copy.count" (.var "graph.n"))
        (copyArray "graph.degree" dst)))

theorem saveDegrees_spec {n : ℕ}
    (H : ThresholdGraph n)
    (dst : String)
    (hdegreeNe : "graph.degree" ≠ dst)
    (hedgesNe : "graph.edges" ≠ dst)
    (B : ℕ) (hB : n * n + n + 1 < B)
    (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords H ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs dst).length = n)
      (saveDegrees dst)
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords H ∧
        τ.arrs dst = graphOutDegreeWords H ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + ((17 * n + 19) * n + 6) +
        2 + (12 * n + 6)) := by
  intro σ ⟨hn, hsrc, hdegreeLen, hdstLen⟩
  have hnB : n < B := by omega
  have hNB : n * n < B := by omega
  have hnEval : (Expr.var "graph.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.n") (by simpa only [hn] using hnB))
  let υ := σ.setVar "graph.count" n
  have hrCount : Run B
      (.assign "graph.count" (.var "graph.n"))
      σ υ 2 := by
    simpa [υ, Expr.size] using (Run.assign hnEval)
  obtain ⟨θ, hrScan, hdegree, hsrcθ, hnθ, _,
      hinθ, houtθ⟩ :=
    (scanAllDegrees_spec H B hB3 hNB hnB)
      υ ⟨by simpa [υ] using hdegreeLen,
        by simpa [υ] using hsrc,
        by simpa [υ, Env.setVar] using hn,
        by simp [υ, Env.setVar]⟩
  have hdstLenθ : (θ.arrs dst).length = n := by
    rw [hrScan.frame_arr dst (by
      change dst ∉ ["graph.degree"]
      simpa using hdegreeNe.symm)]
    simpa [υ] using hdstLen
  have hnEvalθ : (Expr.var "graph.n").evalB B θ =
      some n := by
    simpa only [hnθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.n") (by simpa only [hnθ] using hnB))
  let ρ := θ.setVar "copy.count" n
  have hrCopyCount : Run B
      (.assign "copy.count" (.var "graph.n"))
      θ ρ 2 := by
    simpa [ρ, Expr.size] using (Run.assign hnEvalθ)
  have hword : ∀ w ∈ graphOutDegreeWords H, w < B := by
    intro w hw
    have hw' : w ∈ List.ofFn
        (fun u : Fin n => (H.outNeighbors u).card) := by
      simpa [graphOutDegreeWords] using hw
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hw'
    have hbound : (H.outNeighbors u).card ≤ n := by
      calc
        (H.outNeighbors u).card ≤
            (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  obtain ⟨τ, hrCopy, hdst, hdegreeτ, _,
      hinτ, houtτ⟩ :=
    (copyArray_spec "graph.degree" dst
      hdegreeNe (graphOutDegreeWords H) B
      (by simpa [graphOutDegreeWords_length] using hnB)
      hword) ρ ⟨by simpa [ρ, graphOutDegreeWords_length] using hdstLenθ,
        by simpa [ρ] using hdegree,
        by simp [ρ, Env.setVar, graphOutDegreeWords_length]⟩
  have hnτ : τ.vars "graph.n" = n := by
    rw [hrCopy.frame_var "graph.n" (by
      change "graph.n" ∉ (copyArray "graph.degree" "").wvars
      decide)]
    simpa [ρ, Env.setVar] using hnθ
  have hsrcτ : τ.arrs "graph.edges" = graphEdgeWords H := by
    rw [hrCopy.frame_arr "graph.edges" (by
      change "graph.edges" ∉ [dst]
      simpa using hedgesNe)]
    simpa [ρ] using hsrcθ
  refine ⟨τ, ?_, hnτ, hsrcτ, hdst, ?_, ?_⟩
  · have hCost : 2 + (((17 * n + 19) * n + 6) + (2 + (12 * (graphOutDegreeWords H).length + 6))) =
        2 + ((17 * n + 19) * n + 6) + 2 + (12 * n + 6) := by
      rw [graphOutDegreeWords_length]
      omega
    simpa only [saveDegrees, hCost] using
      (hrCount.seq (hrScan.seq
        (hrCopyCount.seq hrCopy)))
  · exact hinτ.trans
      ((hrCopyCount.frame_inp (by decide)).trans
        (hinθ.trans (hrCount.frame_inp (by decide))))
  · exact houtτ.trans
      ((hrCopyCount.out_eq (by decide)).trans
        (houtθ.trans (hrCount.out_eq (by decide))))

end GraphDegreeUnrestrictedSaveRAM
end FairDivision.FE.Hardness
