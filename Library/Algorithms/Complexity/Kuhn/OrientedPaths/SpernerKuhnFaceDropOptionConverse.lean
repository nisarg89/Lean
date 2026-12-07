import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropOption

/-!
# Converse for the finite optional lower-face decoder

A successful optional drop is possible only on a zero facet in the old face.
The proved boundary-face converse then reconstructs the upper cell as the
canonical lift of the decoded lower cell. This is the soundness bridge for a
constructive downward directed-edge test. The focused axiom audit compiles.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every successful optional lower-face decode reconstructs the original
upper cell when lifted. -/
theorem kuhnFaceDrop?_some_lift {d q : ℕ}
    (upper : Cell (d + 2) q) (lower : Cell (d + 1) q)
    (h : kuhnFaceDrop? upper = some lower) :
    kuhnFaceLiftCell lower = upper := by
  by_cases hb : kuhnZeroFacetOnOldFaceBool upper = true
  · let hface : ∀ v ∈ facetVerts upper 0,
        v.1 (Fin.last (d + 2)) = 0 :=
      kuhnZeroFacetOnOldFace.to_face upper
        ((kuhnZeroFacetOnOldFaceBool_eq_true_iff upper).mp hb)
    have hc : kuhnFaceDropCellComputable upper hface = lower := by
      simpa only [kuhnFaceDrop?, dif_pos hb, Option.some.injEq] using h
    rw [← hc, kuhnFaceDropCellComputable_eq]
    exact kuhnFaceDropCell_lift_eq upper hface
  · simp [kuhnFaceDrop?, hb] at h

end FairDivision.FE
