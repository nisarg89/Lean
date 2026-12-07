import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedSaveRAM

/-!
# Outdegree array for any FE graph

The fixed graph-degree save command is run without any degree promise.
Its output array contains the exact finite outdegrees for later checking.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphOutDegreeUnrestrictedSaveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeUnrestrictedSaveRAM

/-- Save the outgoing degree of every source vertex. -/
def saveOutDegrees : Com :=
  saveDegrees "graph.outdegree"

theorem saveOutDegrees_spec {n : ℕ}
    (G : ThresholdGraph n)
    (B : ℕ) (hB : n * n + n + 1 < B)
    (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        (σ.arrs "graph.degree").length = n ∧
        (σ.arrs "graph.outdegree").length = n)
      saveOutDegrees
      (fun σ τ =>
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + ((17 * n + 19) * n + 6) +
        2 + (12 * n + 6)) := by
  simpa [saveOutDegrees] using
    (saveDegrees_spec G "graph.outdegree"
      (by decide) (by decide) B hB hB3)

end GraphOutDegreeUnrestrictedSaveRAM
end FairDivision.FE.Hardness
