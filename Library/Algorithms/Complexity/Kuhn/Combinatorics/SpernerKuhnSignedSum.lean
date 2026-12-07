import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnColorDuplicate
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedFacet

/-!
# Signed-door sum in a nonrainbow Kuhn cell

The cofactor identity and duplicate-color determinant zero imply that the
sum of the signed low-color facet values vanishes. Since the local door
count is at most two and non-door determinants vanish, this is the
algebraic invariant for choosing the opposite directed exit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The unsigned alternating low-color cofactor sum vanishes in a
nonrainbow cell. -/
theorem kuhnFacetColorDet_alternating_sum_zero {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (hnot : ¬ SpernerND.isPanchromatic color c.simplexVerts) :
    (∑ m : Fin (d + 1),
      (-1 : ℤ) ^ m.val * kuhnFacetColorDet color c m) = 0 := by
  have hzero :=
    kuhnAugmentedColorMatrix_det_zero_of_not_panchromatic color c hnot
  rw [kuhnAugmentedColorMatrix_det_expand] at hzero
  have hfactor :
      (-1 : ℤ) ^ d *
        (∑ m : Fin (d + 1),
          (-1 : ℤ) ^ m.val * kuhnFacetColorDet color c m) =
      ∑ m : Fin (d + 1),
        (-1 : ℤ) ^ (d + m.val) * kuhnFacetColorDet color c m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [pow_add]
    ring
  rw [← hfactor] at hzero
  rcases mul_eq_zero.mp hzero with hneg | hsum
  · exact False.elim ((by simp : (-1 : ℤ) ^ d ≠ 0) hneg)
  · exact hsum

/-- The signed facet values of a nonrainbow Kuhn cell sum to zero. -/
theorem kuhnSignedFacet_sum_zero_of_not_panchromatic {d q : ℕ}
    (color : Pt d q → Fin (d + 1)) (c : Cell d q)
    (hnot : ¬ SpernerND.isPanchromatic color c.simplexVerts) :
    (∑ m : Fin (d + 1), kuhnSignedFacet color c m) = 0 := by
  simp only [kuhnSignedFacet, mul_assoc]
  rw [← Finset.mul_sum]
  simp [kuhnFacetColorDet_alternating_sum_zero color c hnot]

end FairDivision.FE
