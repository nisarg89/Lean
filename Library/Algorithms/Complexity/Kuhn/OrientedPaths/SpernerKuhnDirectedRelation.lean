import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedBoundary
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRainbow
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneBoundaryUnique

/-!
# Directed recursive Kuhn door relation

This mathematical relation gives the three local kinds of directed edges:
a negative ordinary door crosses laterally, a rainbow cell routes vertically
according to its one ordinary door's raw sign, and the external source
enters the canonical one-dimensional cell. Later modules must prove the
relation has at most one incoming and outgoing edge at each state and
compile the resulting pointers to polynomial-size Boolean circuits.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Directed edges between dimension-tagged Kuhn cells and an external
source. A positive ordinary door enters its cell; a negative one leaves. -/
inductive KuhnNestedEdge {n q : ℕ} (C : KuhnNestedColoring n q) :
    KuhnRecursiveState n q → KuhnRecursiveState n q → Prop where
  | lateral (j : Fin n) (c c' : Cell (j.val + 1) q)
      (m : Fin (j.val + 2))
      (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0)
      (hn : kuhnFacetNeighbor? c m = some c') :
      KuhnNestedEdge C (some ⟨j, c⟩) (some ⟨j, c'⟩)
  | upward (j : Fin n) (hj : j.val + 1 < n)
      (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
      (hp : SpernerND.isPanchromatic
        (C.color j).color c.simplexVerts)
      (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩) :
      KuhnNestedEdge C (some ⟨j, c⟩)
        (some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩)
  | downward (j : Fin n) (hj : j.val + 1 < n)
      (c : Cell (j.val + 1) q) (m : Fin (j.val + 2))
      (hp : SpernerND.isPanchromatic
        (C.color j).color c.simplexVerts)
      (hneg : C.rawSignedPort ⟨j, (c, m)⟩ < 0) :
      KuhnNestedEdge C
        (some ⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩)
        (some ⟨j, c⟩)
  | source (hn : 0 < n) (hq : 0 < q) :
      KuhnNestedEdge C none
        (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)

end FairDivision.FE
