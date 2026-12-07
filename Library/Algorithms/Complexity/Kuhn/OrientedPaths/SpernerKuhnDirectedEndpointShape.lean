import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedNoInteriorEndpoints

/-!
# Shape of any active directed endpoint

An ordinary-door cell with a missing incoming or outgoing graph edge must
be rainbow and lie in the top dimension. The remaining bridge identifies
all graph-active cells with ordinary-door cells, and proves the edge
relation has at most one incoming and outgoing edge at each cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- An ordinary-door endpoint must be a top-dimensional rainbow cell. -/
theorem KuhnNestedColoring.door_endpoint_top_rainbow {n q : ℕ}
    (C : KuhnNestedColoring n q) (hq : 0 < q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (hdoor : ∃ m : Fin (j.val + 2), C.isDoor ⟨j, (c, m)⟩)
    (hmissing :
      (¬ ∃ s : KuhnRecursiveState n q,
        KuhnNestedEdge C s (some ⟨j, c⟩)) ∨
      (¬ ∃ t : KuhnRecursiveState n q,
        KuhnNestedEdge C (some ⟨j, c⟩) t)) :
    j.val + 1 = n ∧
      isPanchromatic (C.color j).color c.simplexVerts := by
  have hp : isPanchromatic (C.color j).color c.simplexVerts := by
    by_contra hnot
    obtain ⟨hin, hout⟩ := C.nonrainbow_has_in_out hq j c hnot hdoor
    rcases hmissing with hmiss | hmiss
    · exact hmiss hin
    · exact hmiss hout
  refine ⟨?_, hp⟩
  by_contra hne
  have hj : j.val + 1 < n := by
    have hlt := j.isLt
    omega
  obtain ⟨hin, hout⟩ := C.lower_rainbow_has_in_out hq j hj c hp
  rcases hmissing with hmiss | hmiss
  · exact hmiss hin
  · exact hmiss hout

end FairDivision.FE
