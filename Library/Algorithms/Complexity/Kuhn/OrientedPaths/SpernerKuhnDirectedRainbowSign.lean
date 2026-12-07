import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRainbow
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting

/-!
# A rainbow cell cannot have ordinary doors of both raw signs

Its single door cannot simultaneously carry a positive and a negative
incidence. This is the local cross-case contradiction in directed graph
degree-one proofs.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- A rainbow nested cell has no positive and negative ordinary doors at
different facets. -/
theorem KuhnNestedColoring.rainbow_no_opposite_raw_signs {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (hp : isPanchromatic (C.color j).color c.simplexVerts)
    (m k : Fin (j.val + 2))
    (hpos : 0 < C.rawSignedPort ⟨j, (c, m)⟩)
    (hneg : C.rawSignedPort ⟨j, (c, k)⟩ < 0) : False := by
  have hdm : C.isDoor ⟨j, (c, m)⟩ :=
    (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, m)⟩).mp (by omega)
  have hdk : C.isDoor ⟨j, (c, k)⟩ :=
    (C.rawSignedPort_ne_zero_iff_door ⟨j, (c, k)⟩).mp (by omega)
  obtain ⟨u, _, hu⟩ := C.rainbow_unique_door j c hp
  have hm : m = u := hu m hdm
  have hk : k = u := hu k hdk
  rw [hm] at hpos
  rw [hk] at hneg
  omega

end FairDivision.FE
