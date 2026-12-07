import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeSaveGenericRAM

/-!
# FE outgoing-degree producer

The source orientation instantiates the shared costed degree-save
program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphOutDegreeSaveRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeSaveGenericRAM

/-- Save the outgoing degree of every source vertex. -/
def saveOutDegrees : Com :=
  saveDegrees "graph.outdegree"

theorem saveOutDegrees_spec {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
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
  have hdeg : ∀ u : Fin n,
      (G.outNeighbors u).card ≤ 2 := by
    intro u
    exact (hG.2.2 u).2
  simpa [saveOutDegrees] using
    (saveDegrees_spec G hdeg "graph.outdegree"
      (by decide) (by decide) B hB hB3)

end GraphOutDegreeSaveRAM
end FairDivision.FE.Hardness
