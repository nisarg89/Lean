import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnOneSourceDoor

/-! The initial boundary door has positive raw Kuhn orientation. -/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The canonical one-dimensional external door has signed value one. -/
theorem kuhnOneSource_zero_signed (q : ℕ) (hq : 0 < q)
    (C : SpernerColoring 1 q) :
    kuhnSignedFacet C.color (kuhnOneSourceCell q hq) 0 = 1 := by
  have hc : C.color ((kuhnOneSourceCell q hq).vertex (Fin.last 1)) = 0 := by
    rw [kuhnOneSourceCell_vertex_last]
    exact kuhnOneSource_corner_color q hq C
  have hidx : (Fin.last 1 : Fin 2) = 1 := by decide
  rw [hidx] at hc
  have hs : kuhnCellSign (kuhnOneSourceCell q hq) = 1 := by
    simp [kuhnCellSign, kuhnOneSourceCell]
  have hd : kuhnFacetColorDet C.color (kuhnOneSourceCell q hq) 0 = 1 := by
    rw [kuhnFacetColorDet, Matrix.det_fin_one]
    simp [kuhnFacetColorMatrix, Fin.succAbove_zero, hc]
  simp [kuhnSignedFacet, hs, hd]

end FairDivision.FE
