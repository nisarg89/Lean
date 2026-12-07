import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorBridge

/-!
# Which outer face can contain a Sperner door?

Under the support condition, a facet with every low color cannot lie on an
outer face that sets a low-color coordinate to zero. Consequently every
boundary door lies on the face opposite the last color. The geometric
incidence statement identifying which Kuhn facets are outer boundary
facets is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- A low-color door whose vertices all have zero coordinate `j` forces
`j` to be the omitted top color. -/
theorem spernerDoor_zero_coordinate_eq_last {d q : ℕ}
    (C : SpernerColoring d q) (f : Finset (Pt d q))
    (hdoor : isDoor C.color f)
    (j : Fin (d + 1))
    (hzero : ∀ v ∈ f, v.1 j = 0) :
    j = Fin.last d := by
  by_contra hj
  have hjlow : j ∈ (Finset.univ : Finset (Fin (d + 1))).erase (Fin.last d) :=
    Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  rw [← hdoor.2] at hjlow
  obtain ⟨v, hv, hcolor⟩ := Finset.mem_image.mp hjlow
  have hpos : 0 < v.1 j := C.proper v j hcolor
  have hz : v.1 j = 0 := hzero v hv
  omega

end FairDivision.FE
