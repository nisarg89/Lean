import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRainbow
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedRawRouting

/-!
# Exact vertical raw sign for a chosen lower rainbow door

The vertical sign theorem originally selects the lower rainbow door by
existence. Since a rainbow cell has exactly one ordinary door, its formula
holds for any explicitly chosen door. This form is needed by a local
successor/predecessor pointer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The upper zero-facet raw sign equals that of any chosen ordinary door
of the lower rainbow cell. -/
theorem KuhnNestedColoring.vertical_rawSignedPort_eq_door {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (hj : j.val + 1 < n)
    (c : Cell (j.val + 1) q)
    (hp : SpernerND.isPanchromatic
      (C.color j).color c.simplexVerts)
    (m : Fin (j.val + 2))
    (hd : C.isDoor ⟨j, (c, m)⟩) :
    C.rawSignedPort ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ =
      C.rawSignedPort ⟨j, (c, m)⟩ := by
  obtain ⟨k, hk, heq⟩ := C.vertical_rawSignedPort_equal j hj c hp
  obtain ⟨u, hu, hunique⟩ := C.rainbow_unique_door j c hp
  have hm : m = u := hunique m hd
  have hk' : k = u := hunique k hk
  calc
    C.rawSignedPort ⟨⟨j.val + 1, hj⟩, (kuhnFaceLiftCell c, 0)⟩ =
        C.rawSignedPort ⟨j, (c, k)⟩ := heq
    _ = C.rawSignedPort ⟨j, (c, m)⟩ := by rw [hm, hk']

end FairDivision.FE
