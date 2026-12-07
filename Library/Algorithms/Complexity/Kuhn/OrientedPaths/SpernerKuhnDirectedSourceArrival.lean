import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRainbowSign
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceUnique
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceSign

/-!
# The canonical bottom cell has only the external incoming edge

The source's positive zero facet has no lateral neighbor. No higher cell can
enter a one-dimensional cell by an upward edge, and a downward edge would
require an ordinary negative door on a rainbow cell already carrying the
source's positive door.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- An edge entering the canonical one-dimensional cell begins at the
external source. -/
theorem KuhnNestedEdge.canonical_source_predecessor_unique {n q : ℕ}
    (C : KuhnNestedColoring n q) (hn : 0 < n) (hq : 0 < q)
    (s : KuhnRecursiveState n q)
    (h : KuhnNestedEdge C s
      (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩)) : s = none := by
  have hz : 0 < C.rawSignedPort
      ⟨⟨0, hn⟩, (kuhnOneSourceCell q hq, 0)⟩ := by
    change 0 < kuhnSignedFacet
      (C.color ⟨0, hn⟩).color (kuhnOneSourceCell q hq) 0
    rw [kuhnOneSource_zero_signed q hq (C.color ⟨0, hn⟩)]
    omega
  generalize ht : (some ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ :
      KuhnRecursiveState n q) = t at h
  cases h
  case lateral j c c' m hneg hneighbor =>
    have htarget : (⟨j, c'⟩ : KuhnNestedCell n q) =
        ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ :=
      Option.some.inj ht.symm
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    obtain ⟨k, hfacet, hpos⟩ :=
      C.lateral_edge_target_positive ⟨0, hn⟩ c
        (kuhnOneSourceCell q hq) m hneg hneighbor
    have hk : k = 0 := kuhnSignedFacet_positive_unique
      (C.color ⟨0, hn⟩).color (kuhnOneSourceCell q hq) k 0 hpos hz
    subst k
    have hne : c ≠ kuhnOneSourceCell q hq :=
      (kuhnFacetNeighbor?_sound c (kuhnOneSourceCell q hq) m hneighbor).1.symm
    have hreverse : kuhnFacetNeighbor? (kuhnOneSourceCell q hq) 0 = some c :=
      kuhnFacetNeighbor?_complete (kuhnOneSourceCell q hq) c 0 m
        hfacet.symm hne
    rw [kuhnOneSource_zero_no_neighbor q hq] at hreverse
    cases hreverse
  case upward j hj c m hp hpos =>
    have htarget : (⟨⟨j.val + 1, hj⟩, kuhnFaceLiftCell c⟩ :
        KuhnNestedCell n q) =
        ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ :=
      Option.some.inj ht.symm
    have hidx := congrArg (fun x : KuhnNestedCell n q => x.1.val) htarget
    dsimp at hidx
    omega
  case downward j hj c m hp hneg =>
    have htarget : (⟨j, c⟩ : KuhnNestedCell n q) =
        ⟨⟨0, hn⟩, kuhnOneSourceCell q hq⟩ :=
      Option.some.inj ht.symm
    obtain ⟨hj', hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj'
    cases hc
    exact False.elim (C.rainbow_no_opposite_raw_signs
      ⟨0, hn⟩ (kuhnOneSourceCell q hq) hp 0 m hz hneg)
  case source hn' hq' =>
    rfl

end FairDivision.FE
