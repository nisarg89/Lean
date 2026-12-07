import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnFullColorCofactor

/-!
# Signed boundary flux across adjacent simplex dimensions

The signed zero-facet of a canonical higher-dimensional lift equals the
sum of signed lower facets whose omitted vertex has the top lower color.
This is the algebraic vertical orientation rule; it does not construct an
End-of-Line circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The lifted boundary-door sign is the top-color-weighted sum of the
lower cell's signed facet values. -/
theorem kuhnSignedFacet_lift_zero_sum {d q : ℕ}
    (C : SpernerColoring (d + 2) q)
    (c : Cell (d + 1) q) :
    kuhnSignedFacet C.color (kuhnFaceLiftCell c) 0 =
      ∑ m : Fin (d + 2),
        (if (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1)
         then (1 : ℤ) else 0) *
          kuhnSignedFacet (kuhnFaceColor C).color c m := by
  rw [kuhnSignedFacet_lift_zero, kuhnFullColorMatrix_det_expand]
  simp only [Finset.mul_sum, kuhnSignedFacet]
  apply Finset.sum_congr rfl
  intro m _
  have hpar : (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ (d + 1 + m.val) =
      (-1 : ℤ) ^ m.val := by
    rw [← pow_add]
    have he : (d + 1) + (d + 1 + m.val) = 2 * (d + 1) + m.val := by omega
    rw [he, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℤ) ^ (d + 1) *
        ((kuhnCellSign c : ℤ) *
          ((-1 : ℤ) ^ (d + 1 + m.val) *
            (if (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1)
             then 1 else 0) *
            kuhnFacetColorDet (kuhnFaceColor C).color c m)) =
      (kuhnCellSign c : ℤ) *
        ((-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ (d + 1 + m.val)) *
        (if (kuhnFaceColor C).color (c.vertex m) = Fin.last (d + 1)
         then 1 else 0) *
        kuhnFacetColorDet (kuhnFaceColor C).color c m := by ring
    _ = _ := by rw [hpar]; ring

end FairDivision.FE
