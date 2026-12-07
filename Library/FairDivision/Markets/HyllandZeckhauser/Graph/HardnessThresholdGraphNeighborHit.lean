import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborOrderBridge
import Mathlib.Tactic

/-!
# Exact hit condition for one outgoing-neighbor rank

At a scanned column, the current prefix count equals the desired rank
and the edge word is one exactly when that column is the selected
outgoing neighbor.  The machine target register is updated only in
this case.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

theorem outgoing_rank_hit_iff {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card)
    (j : Fin n) :
    (outDegreePrefix n (graphEdgeWords G) u j.val = r.val ∧
      (graphEdgeWords G).getD
        (u.val * n + j.val) 0 = 1) ↔
      j = selectedOutgoingNeighbor G u r := by
  constructor
  · intro ⟨hrank, hbit⟩
    exact outgoing_rank_unique G u j
      (selectedOutgoingNeighbor G u r)
      (by simpa [(selectedOutgoingNeighbor_spec G u r).1]
        using hrank)
      hbit (selectedOutgoingNeighbor_spec G u r).2
  · intro hj
    subst j
    exact selectedOutgoingNeighbor_spec G u r

end FairDivision.FE.Hardness
