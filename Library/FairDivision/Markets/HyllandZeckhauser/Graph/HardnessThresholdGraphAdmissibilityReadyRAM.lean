import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityGuardRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphRestoreOriginalRAM
import Mathlib.Tactic

/-!
# Total graph preprocessing and promise guard for FE market writers

This standalone command accepts any decoded zero/one dense graph, not
just promised graphs. It saves and scans degrees, restores the original
edge matrix, then sets `graph.admissible` to the exact truth value of
`ThresholdGraph.IsAdmissible`. The market backend can inspect the flag
before entering its admissibility-dependent command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphAdmissibilityReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphUnrestrictedPreprocessRAM GraphRestoreOriginalRAM
open GraphAdmissibilityGuardRAM

/-- One fixed total command to prepare and guard a dense graph. -/
def prepareAndCheckGraph : Com :=
  .seq preprocessGraph
    (.seq restoreOriginalEdges checkGraphAdmissible)

def prepareAndCheckGraphCost (n : ℕ) : ℕ :=
  ((12 * (n * n) + 10) +
    (2 + ((17 * n + 19) * n + 6) +
      2 + (12 * n + 6)) +
    (4 + (28 * (n * n) + 6) +
      4 + (12 * (n * n) + 6)) +
    (2 + ((17 * n + 19) * n + 6) +
      2 + (12 * n + 6))) +
  (12 * (n * n) + 10) +
  (35 * n + 14)

/-- Exact reusable postcondition, including restored edge order. -/
theorem prepareAndCheckGraph_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (hB : n * n + n + 1 < B)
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
      prepareAndCheckGraph
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.vars "graph.admissible" =
          (if G.IsAdmissible then 1 else 0) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (prepareAndCheckGraphCost n) := by
  intro σ hpre
  obtain ⟨υ, hrPrep, hnυ, horiginalυ,
      houtυ, hinυ, hedgesυ, hinpυ, houtpυ⟩ :=
    (preprocessGraph_spec G B hB hB3) σ hpre
  have hlenEdgesυ : (υ.arrs "graph.edges").length =
      n * n := by
    rw [hedgesυ]
    exact transposedEdgeWords_length G
  obtain ⟨θ, hrRestore, hnθ, horiginalθ,
      hedgesθ, hinpθ, houtpθ⟩ :=
    (restoreOriginalEdges_spec G B hB3
      (by omega)) υ
      ⟨hnυ, horiginalυ, hlenEdgesυ⟩
  have hinθ : θ.arrs "graph.indegree" =
      graphInDegreeWords G := by
    rw [hrRestore.frame_arr "graph.indegree"
      (by decide)]
    exact hinυ
  have houtθ : θ.arrs "graph.outdegree" =
      graphOutDegreeWords G := by
    rw [hrRestore.frame_arr "graph.outdegree"
      (by decide)]
    exact houtυ
  obtain ⟨τ, hrGuard, hflagτ, hnτ,
      harrτ, hinpτ, houtpτ⟩ :=
    (checkGraphAdmissible_spec G B
      (by omega) hB3) θ
      ⟨hnθ, hinθ, houtθ⟩
  refine ⟨τ, ?_, hnτ, ?_, ?_, ?_,
    ?_, hflagτ, ?_, ?_⟩
  · simpa [prepareAndCheckGraph,
      prepareAndCheckGraphCost,
      Nat.add_assoc] using
      (hrPrep.seq (hrRestore.seq hrGuard))
  · rw [harrτ]
    exact hedgesθ
  · rw [harrτ]
    exact horiginalθ
  · rw [harrτ]
    exact houtθ
  · rw [harrτ]
    exact hinθ
  · exact hinpτ.trans (hinpθ.trans hinpυ)
  · exact houtpτ.trans (houtpθ.trans houtpυ)

end GraphAdmissibilityReadyRAM
end FairDivision.FE.Hardness
