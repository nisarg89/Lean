import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnTwoDoorSigns

/-!
# A Kuhn cell has at most one door of each orientation

The signed facet values give a finite, computable local orientation test.
The uniqueness argument uses the one-door rainbow endpoint and the opposite
signs of the two doors in a nonrainbow cell. No boundary pairing is claimed.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN
open SpernerND

private theorem two_doors_force_nonrainbow {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m n : Fin (d + 1)) (hmn : m ≠ n)
    (hm : isDoor color (facetVerts c m))
    (hn : isDoor color (facetVerts c n)) :
    ¬ isPanchromatic color c.simplexVerts := by
  intro hp
  have hcount : kuhnDoorCount color c = 1 :=
    (kuhnPanchromatic_iff_one_door color c).mp hp
  have hsub : ({m, n} : Finset (Fin (d + 1))) ⊆
      Finset.univ.filter (fun k => isDoor color (facetVerts c k)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hcard : ({m, n} : Finset (Fin (d + 1))).card = 2 := by
    simp [hmn]
  have hle := Finset.card_le_card hsub
  unfold kuhnDoorCount at hcount
  omega

/-- Two distinct doors cannot both carry positive signed value. -/
theorem kuhnSignedFacet_positive_unique {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m n : Fin (d + 1))
    (hm : 0 < kuhnSignedFacet color c m)
    (hn : 0 < kuhnSignedFacet color c n) : m = n := by
  by_contra hmn
  have hdm : isDoor color (facetVerts c m) :=
    (kuhnSignedFacet_ne_zero_iff_door color c m).mp (by omega)
  have hdn : isDoor color (facetVerts c n) :=
    (kuhnSignedFacet_ne_zero_iff_door color c n).mp (by omega)
  have hnot := two_doors_force_nonrainbow color c m n hmn hdm hdn
  have hsign := kuhnSignedFacet_opposite_of_two_doors
    color c m n hmn hdm hdn hnot
  omega

/-- Two distinct doors cannot both carry negative signed value. -/
theorem kuhnSignedFacet_negative_unique {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (m n : Fin (d + 1))
    (hm : kuhnSignedFacet color c m < 0)
    (hn : kuhnSignedFacet color c n < 0) : m = n := by
  by_contra hmn
  have hdm : isDoor color (facetVerts c m) :=
    (kuhnSignedFacet_ne_zero_iff_door color c m).mp (by omega)
  have hdn : isDoor color (facetVerts c n) :=
    (kuhnSignedFacet_ne_zero_iff_door color c n).mp (by omega)
  have hnot := two_doors_force_nonrainbow color c m n hmn hdm hdn
  have hsign := kuhnSignedFacet_opposite_of_two_doors
    color c m n hmn hdm hdn hnot
  omega

end FairDivision.FE
