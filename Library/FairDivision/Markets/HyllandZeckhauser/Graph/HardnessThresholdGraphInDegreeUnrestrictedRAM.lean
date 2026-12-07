import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedAllRAM
import Mathlib.Tactic

/-!
# Exact indegree array for any parsed FE graph

Applying the unrestricted fixed row scan to the dense transpose
computes every original indegree without assuming the market graph
promise. The physical scan command is unchanged.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphInDegreeUnrestrictedRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeUnrestrictedAllRAM

/-- Transposed-edge row scans compute the exact original indegrees
for every finite Boolean graph. -/
theorem scanAllInDegrees_unrestricted_spec {n : ℕ}
    (G : ThresholdGraph n)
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
  simpa [transposedEdgeWords, graphInDegreeWords]
    using (scanAllDegrees_spec G.transpose
      B hB hNB hnB)

end GraphInDegreeUnrestrictedRAM
end FairDivision.FE.Hardness
