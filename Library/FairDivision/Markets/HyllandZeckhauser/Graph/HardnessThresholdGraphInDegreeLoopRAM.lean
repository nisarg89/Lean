import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeLoopRAM

/-!
# FE indegree array from the costed transpose and row scan

The all-vertices row scan is reused verbatim on the transposed source
edge array.  The resulting degree list is the incoming-degree list of
the original graph.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphInDegreeLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeLoopRAM

/-- The fixed row-scan program, with the transposed source array as its
input, writes every exact indegree. -/
theorem scanAllInDegrees_spec {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B)
    (hnB : n < B) :
    Spec B
      (fun σ =>
        (σ.arrs "graph.degree").length = n ∧
        σ.arrs "graph.edges" = transposedEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.count" = n)
      scanAllDegrees
      (fun σ τ =>
        τ.arrs "graph.degree" = graphInDegreeWords G ∧
        τ.arrs "graph.edges" = transposedEdgeWords G ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.u" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((17 * n + 19) * n + 6) := by
  have hdeg : ∀ u : Fin n,
      (G.transpose.outNeighbors u).card ≤ 2 := by
    intro u
    rw [G.transpose_outNeighbors]
    exact hG.2.1 u
  simpa [transposedEdgeWords, graphInDegreeWords]
    using (scanAllDegrees_spec G.transpose hdeg
      B hB hNB hnB)

end GraphInDegreeLoopRAM
end FairDivision.FE.Hardness
