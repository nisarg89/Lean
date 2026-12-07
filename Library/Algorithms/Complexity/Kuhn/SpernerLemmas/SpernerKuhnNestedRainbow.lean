import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedDoorSelect
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorBridge

/-!
# One ordinary door at a nested rainbow cell

A fully colored nested Kuhn cell has exactly one ordinary low-color door.
This includes top-dimensional rainbow output cells and lower-dimensional
cells that receive an additional upward routing edge.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Every rainbow nested cell has exactly one ordinary door. -/
theorem KuhnNestedColoring.rainbow_unique_door {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (hp : isPanchromatic (C.color j).color c.simplexVerts) :
    ∃! m : Fin (j.val + 2),
      C.isDoor ⟨j, (c, m)⟩ := by
  let doors : Finset (Fin (j.val + 2)) :=
    Finset.univ.filter fun m =>
      SpernerND.isDoor (C.color j).color (facetVerts c m)
  have hcard : doors.card = 1 :=
    (kuhnPanchromatic_iff_one_door (C.color j).color c).mp hp
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  refine ⟨m, ?_, ?_⟩
  · have hmem : m ∈ doors := by simp [hm]
    exact (Finset.mem_filter.mp hmem).2
  · intro k hk
    have hmem : k ∈ doors :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    simpa [hm] using hmem

end FairDivision.FE
