import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborHit
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdOutDegreeStepRAM
import Mathlib.Tactic

/-!
# Fixed graph-row program for a selected outgoing neighbor

The selector scans the whole row once.  It stores the current column
exactly when the preceding one-bit count equals the requested rank and
the current edge is present.  The rank-hit theorem proves that exactly
one store is possible.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NeighborSelectProgram

open Lax808846Proofs.Imp
open OutDegreeStepRAM

def edgeIndexExpr : Expr :=
  .add (.mul (.var "graph.u") (.var "graph.n"))
    (.var "graph.j")

def currentEdgeExpr : Expr :=
  .get "graph.edges" edgeIndexExpr

def markSelectedNeighbor : Com :=
  .ite (.eq (.var "graph.acc") (.var "descriptor.rank"))
    (.ite (.eq currentEdgeExpr (.lit 1))
      (.assign "descriptor.target" (.var "graph.j"))
      .skip)
    .skip

def selectedNeighborStep : Com :=
  .seq markSelectedNeighbor outDegreeStep

def selectOutgoingNeighbor : Com :=
  .seq (.assign "graph.acc" (.lit 0))
    (.seq (.assign "graph.j" (.lit 0))
      (.while (.lt (.var "graph.j") (.var "graph.n"))
        selectedNeighborStep))

/-- The loop's semantic state after `i` columns. -/
def SelectInvariant {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card)
    (σ : Env) : Prop :=
  σ.arrs "graph.edges" = graphEdgeWords G ∧
  σ.vars "graph.n" = n ∧
  σ.vars "graph.u" = u.val ∧
  σ.vars "descriptor.rank" = r.val ∧
  σ.vars "graph.acc" =
    outDegreePrefix n (graphEdgeWords G) u
      (σ.vars "graph.j") ∧
  σ.vars "graph.j" ≤ n ∧
  ((selectedOutgoingNeighbor G u r).val <
      σ.vars "graph.j" →
    σ.vars "descriptor.target" =
      (selectedOutgoingNeighbor G u r).val)

end NeighborSelectProgram
end FairDivision.FE.Hardness
