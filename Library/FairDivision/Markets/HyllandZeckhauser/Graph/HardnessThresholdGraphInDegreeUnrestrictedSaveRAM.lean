import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedSaveRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphInDegreeUnrestrictedRAM

/-!
# Indegree array for any FE graph

The same fixed degree-save command on the transposed adjacency array
writes every original indegree, even when it exceeds the market's
admissibility threshold.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphInDegreeUnrestrictedSaveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeUnrestrictedSaveRAM

/-- Save the incoming degree of every source vertex after transposing
the working adjacency array. -/
def saveInDegrees : Com :=
  saveDegrees "graph.indegree"

theorem saveInDegrees_spec {n : ℕ}
    (G : ThresholdGraph n)
    (B : ℕ) (hB : n * n + n + 1 < B)
    (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = transposedEdgeWords G ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.indegree").length = n)
      saveInDegrees
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = transposedEdgeWords G ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + ((17 * n + 19) * n + 6) +
        2 + (12 * n + 6)) := by
  simpa [saveInDegrees, transposedEdgeWords,
    graphInDegreeWords] using
    (saveDegrees_spec G.transpose "graph.indegree"
      (by decide) (by decide) B hB hB3)

end GraphInDegreeUnrestrictedSaveRAM
end FairDivision.FE.Hardness
