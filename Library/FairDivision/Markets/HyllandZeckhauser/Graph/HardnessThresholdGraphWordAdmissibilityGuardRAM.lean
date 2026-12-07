import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityReadyRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphEdgeReadLoopRAM
import Mathlib.Tactic

/-!
# Public graph-word reader with a total admissibility guard

Every canonical dense Boolean graph word can be read and checked,
including graphs that fail the market degree promise. The fixed
command leaves the framed answer suffix unread, restores the original
edge matrix, and writes the exact admissibility bit. The market and HZ
answer dispatchers can share this front end.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphWordAdmissibilityGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM GraphBitHeaderRAM
open GraphEdgeReadLoopRAM GraphAdmissibilityReadyRAM

/-- Only the graph arrays needed for total degree checking. -/
def GuardWorkspace {n : ℕ}
    (_G : ThresholdGraph n) (σ : Env) : Prop :=
  (σ.arrs "graph.edges").length = n * n ∧
  (σ.arrs "graph.original").length = n * n ∧
  (σ.arrs "graph.transpose").length = n * n ∧
  (σ.arrs "graph.degree").length = n ∧
  (σ.arrs "graph.outdegree").length = n ∧
  (σ.arrs "graph.indegree").length = n

/-- Read the canonical public graph word, then check its degree
promise without assuming the promise. -/
def readGraphWordAndCheck : Com :=
  .seq readBitGraphHeader
    (.seq readGraphEdges prepareAndCheckGraph)

def readGraphWordAndCheckCost (n : ℕ) : ℕ :=
  ((9 * (Nat.size n + 1) + 8) +
    (25 * Nat.size n + 22) + 2 + 4) +
  (12 * (n * n) + 6) +
  prepareAndCheckGraphCost n

/-- Exact all-graph front-end contract, including rejection of empty
and degree-invalid graphs. -/
theorem readGraphWordAndCheck_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hGraphB : n * n + n + 1 < B)
    (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (thresholdGraphBits G) ++ tail ∧
        GuardWorkspace G σ)
      readGraphWordAndCheck
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.arrs "graph.original" = graphEdgeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.vars "graph.admissible" =
          (if G.IsAdmissible then 1 else 0) ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (readGraphWordAndCheckCost n) := by
  intro σ ⟨hinσ, hwσ⟩
  have hprefix : σ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        (graphEdgeWords G ++ tail) := by
    rw [hinσ, graphInputWord_eq_header_append_edges]
    simp [List.append_assoc]
  obtain ⟨υ, hrHeader, hnυ, hcountυ,
      hinυ, houtυ⟩ :=
    readBitGraphHeader_spec n B
      (graphEdgeWords G ++ tail)
      hbinaryB hGraphB σ hprefix
  have hlenEdgesυ : (υ.arrs "graph.edges").length =
      n * n := by
    rw [hrHeader.frame_arr "graph.edges" (by decide)]
    exact hwσ.1
  obtain ⟨θ, hrEdges, hedgesθ,
      hinθ, houtθ⟩ :=
    (readGraphEdges_spec G tail B
      (by omega) (by omega)) υ
      ⟨hlenEdgesυ, hcountυ, hinυ⟩
  have hnθ : θ.vars "graph.n" = n := by
    rw [hrEdges.frame_var "graph.n" (by decide)]
    exact hnυ
  have hrRead := hrHeader.seq hrEdges
  have hlenOriginalθ :
      (θ.arrs "graph.original").length = n * n := by
    rw [hrRead.frame_arr "graph.original" (by decide)]
    exact hwσ.2.1
  have hlenTransposeθ :
      (θ.arrs "graph.transpose").length = n * n := by
    rw [hrRead.frame_arr "graph.transpose" (by decide)]
    exact hwσ.2.2.1
  have hlenDegreeθ :
      (θ.arrs "graph.degree").length = n := by
    rw [hrRead.frame_arr "graph.degree" (by decide)]
    exact hwσ.2.2.2.1
  have hlenOutθ :
      (θ.arrs "graph.outdegree").length = n := by
    rw [hrRead.frame_arr "graph.outdegree" (by decide)]
    exact hwσ.2.2.2.2.1
  have hlenInθ :
      (θ.arrs "graph.indegree").length = n := by
    rw [hrRead.frame_arr "graph.indegree" (by decide)]
    exact hwσ.2.2.2.2.2
  obtain ⟨τ, hrCheck, hnτ, hedgeτ,
      horiginalτ, houtDegreeτ,
      hinDegreeτ, hflagτ, hinpτ, houtpτ⟩ :=
    (prepareAndCheckGraph_spec G B
      hGraphB hB3) θ
      ⟨hnθ, hedgesθ, hlenOriginalθ,
       hlenTransposeθ, hlenDegreeθ,
       hlenOutθ, hlenInθ⟩
  refine ⟨τ, ?_, hnτ, hedgeτ,
    horiginalτ, houtDegreeτ, hinDegreeτ,
    hflagτ, ?_, ?_⟩
  · simpa [readGraphWordAndCheck,
      readGraphWordAndCheckCost,
      Nat.add_assoc] using
      (hrHeader.seq (hrEdges.seq hrCheck))
  · exact hinpτ.trans hinθ
  · exact houtpτ.trans (houtθ.trans houtυ)

end GraphWordAdmissibilityGuardRAM
end FairDivision.FE.Hardness
