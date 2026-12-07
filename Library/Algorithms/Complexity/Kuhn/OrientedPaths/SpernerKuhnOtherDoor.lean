import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnTwoDoorSigns
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorBridge

/-!
# The second door of a nonrainbow Kuhn cell

The abstract Sperner count is even outside a rainbow cell, and the local
count is at most two. Therefore any one door of a nonrainbow cell has a
distinct partner. The signed cofactor identity makes their raw incidences
opposite.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN SpernerND

/-- Every door of a nonrainbow cell has a distinct door with the opposite
signed incidence. -/
theorem kuhnOtherDoor_of_nonrainbow {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1))
    (hm : isDoor color (facetVerts c m))
    (hnot : ¬ isPanchromatic color c.simplexVerts) :
    ∃ k : Fin (d + 1), k ≠ m ∧
      isDoor color (facetVerts c k) ∧
      kuhnSignedFacet color c k = -kuhnSignedFacet color c m := by
  let doors : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun k => isDoor color (facetVerts c k)
  have hmD : m ∈ doors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hpos : 0 < doors.card := Finset.card_pos.mpr ⟨m, hmD⟩
  have hmod : doors.card % 2 = 0 := by
    have h := simplexDoorCount_mod_two color c.simplexVerts
      c.simplexVerts_card
    rw [← kuhnDoorCount_eq_abstract] at h
    simpa [kuhnDoorCount, doors, hnot] using h
  have hle : doors.card ≤ 2 := by
    simpa [kuhnDoorCount, doors] using kuhnDoorCount_le_two color c
  have htwo : doors.card = 2 := by omega
  have hsmall : ({m} : Finset (Fin (d + 1))).card < doors.card := by
    simpa [htwo]
  obtain ⟨k, hkD, hkm⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hk : isDoor color (facetVerts c k) := (Finset.mem_filter.mp hkD).2
  have hne : k ≠ m := by simpa using hkm
  refine ⟨k, hne, hk, ?_⟩
  exact kuhnSignedFacet_opposite_of_two_doors color c m k hne.symm hm hk hnot

/-- A nonrainbow cell with any door has one positive and one negative raw
signed door, so its ordinary lateral/boundary routing is balanced. -/
theorem kuhnNonrainbow_has_both_door_signs {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (hnot : ¬ isPanchromatic color c.simplexVerts)
    (hex : ∃ m : Fin (d + 1), isDoor color (facetVerts c m)) :
    ∃ mp mn : Fin (d + 1),
      0 < kuhnSignedFacet color c mp ∧
      kuhnSignedFacet color c mn < 0 := by
  obtain ⟨m, hm⟩ := hex
  obtain ⟨k, _, hk, hs⟩ :=
    kuhnOtherDoor_of_nonrainbow color c m hm hnot
  have hraw : kuhnSignedFacet color c m ≠ 0 :=
    (kuhnSignedFacet_ne_zero_iff_door color c m).mpr hm
  by_cases hpos : 0 < kuhnSignedFacet color c m
  · refine ⟨m, k, hpos, ?_⟩
    rw [hs]
    omega
  · have hneg : kuhnSignedFacet color c m < 0 := by omega
    refine ⟨k, m, ?_, hneg⟩
    rw [hs]
    omega

end FairDivision.FE
