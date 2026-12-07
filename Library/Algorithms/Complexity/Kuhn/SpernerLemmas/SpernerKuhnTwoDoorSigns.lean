import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedSum
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDoorDetUnit
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnDetNonzeroDoor

/-!
# Opposite signs at the two doors of a nonrainbow Kuhn cell

The augmented color determinant gives zero total signed facet value.
When the only doors are two distinct facets, all other summands vanish,
so the two directed door values are opposites.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

/-- Non-doors have zero signed facet value. -/
theorem kuhnSignedFacet_eq_zero_of_not_door {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) (hnot : ¬ isDoor color (facetVerts c m)) :
    kuhnSignedFacet color c m = 0 := by
  have hdet : kuhnFacetColorDet color c m = 0 := by
    by_contra h
    exact hnot (kuhnFacetColorDet_ne_zero_implies_door color c m h)
  simp [kuhnSignedFacet, hdet]

/-- The signed value is nonzero exactly at a Sperner door. -/
theorem kuhnSignedFacet_ne_zero_iff_door {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m : Fin (d + 1)) :
    kuhnSignedFacet color c m ≠ 0 ↔
      isDoor color (facetVerts c m) := by
  constructor
  · intro hs
    by_contra hd
    exact hs (kuhnSignedFacet_eq_zero_of_not_door color c m hd)
  · intro hd
    unfold kuhnSignedFacet
    exact mul_ne_zero
      (mul_ne_zero (Units.ne_zero (kuhnCellSign c))
        (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)))
      (kuhnDoor_det_ne_zero color c m hd)

/-- In a nonrainbow cell whose only doors are `m` and `n`, the two signed
facet values are opposite. The distinctness and exhaustion hypotheses
are separated from the abstract at-most-two-door count. -/
theorem kuhnSignedFacet_two_doors_opposite {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m n : Fin (d + 1)) (hmn : m ≠ n)
    (hnot : ¬ isPanchromatic color c.simplexVerts)
    (hother : ∀ k : Fin (d + 1), k ≠ m → k ≠ n →
      ¬ isDoor color (facetVerts c k)) :
    kuhnSignedFacet color c n = -kuhnSignedFacet color c m := by
  have hsum := kuhnSignedFacet_sum_zero_of_not_panchromatic color c hnot
  have htwo : (∑ k : Fin (d + 1), kuhnSignedFacet color c k) =
      kuhnSignedFacet color c m + kuhnSignedFacet color c n := by
    calc
      (∑ k : Fin (d + 1), kuhnSignedFacet color c k) =
          ∑ k : Fin (d + 1),
            if k = m then kuhnSignedFacet color c m else
              if k = n then kuhnSignedFacet color c n else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hkm : k = m
        · subst k
          simp
        by_cases hkn : k = n
        · subst k
          simp [hkm]
        · simp [hkm, hkn,
            kuhnSignedFacet_eq_zero_of_not_door color c k (hother k hkm hkn)]
      _ = kuhnSignedFacet color c m + kuhnSignedFacet color c n := by
        have hsplit (k : Fin (d + 1)) :
            (if k = m then kuhnSignedFacet color c m else
              if k = n then kuhnSignedFacet color c n else 0) =
            (if k = m then kuhnSignedFacet color c m else 0) +
              (if k = n then kuhnSignedFacet color c n else 0) := by
          by_cases hkm : k = m
          · subst k
            simp [hmn]
          · simp [hkm]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
  rw [htwo] at hsum
  omega


/-- Two distinct indexed doors of a nonrainbow cell exhaust its possible
doors, by the abstract at-most-two-door theorem. Their signed values are
therefore opposite. -/
theorem kuhnSignedFacet_opposite_of_two_doors {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m n : Fin (d + 1)) (hmn : m ≠ n)
    (hm : isDoor color (facetVerts c m))
    (hn : isDoor color (facetVerts c n))
    (hnot : ¬ isPanchromatic color c.simplexVerts) :
    kuhnSignedFacet color c n = -kuhnSignedFacet color c m := by
  have hother : ∀ k : Fin (d + 1), k ≠ m → k ≠ n →
      ¬ isDoor color (facetVerts c k) := by
    intro k hkm hkn hk
    let doors : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun j => isDoor color (facetVerts c j)
    have hmD : m ∈ doors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    have hnD : n ∈ doors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hkD : k ∈ doors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hsub : ({m, n, k} : Finset (Fin (d + 1))) ⊆ doors := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hmD
      · exact hnD
      · exact hkD
    have hcard : ({m, n, k} : Finset (Fin (d + 1))).card = 3 := by
      have hnm : n ≠ m := Ne.symm hmn
      have hmk : m ≠ k := Ne.symm hkm
      have hnk : n ≠ k := Ne.symm hkn
      simp [hmn, hnm, hkm, hmk, hkn, hnk]
    have hle := Finset.card_le_card hsub
    have hbound := kuhnDoorCount_le_two color c
    change doors.card ≤ 2 at hbound
    omega
  exact kuhnSignedFacet_two_doors_opposite color c m n hmn hnot hother

end FairDivision.FE
