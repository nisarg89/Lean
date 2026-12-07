import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeSaveGenericRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphInDegreeLoopRAM

/-!
# FE incoming-degree producer

The transposed orientation instantiates the same degree-save program.
Its output list is definitionally the source graph's indegree list.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphInDegreeSaveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeSaveGenericRAM

/-- Save the incoming degree of every source vertex after transposing
the working adjacency array. -/
def saveInDegrees : Com :=
  saveDegrees "graph.indegree"

theorem saveInDegrees_spec {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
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
  have hdeg : ∀ u : Fin n,
      (G.transpose.outNeighbors u).card ≤ 2 := by
    intro u
    rw [G.transpose_outNeighbors]
    exact hG.2.1 u
  simpa [saveInDegrees, transposedEdgeWords,
    graphInDegreeWords] using
    (saveDegrees_spec G.transpose hdeg "graph.indegree"
      (by decide) (by decide) B hB hB3)

end GraphInDegreeSaveRAM
end FairDivision.FE.Hardness
