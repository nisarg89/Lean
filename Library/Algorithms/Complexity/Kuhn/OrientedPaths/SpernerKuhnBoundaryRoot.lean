import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerBoundaryDoorFace

/-!
# A root-sum criterion for zero coordinates on Kuhn facets

If a cell starts with zero in one coordinate and no root in a prefix can
increase that coordinate, validity forces the coordinate to remain zero.
For an invalid predecessor move across the last facet, the only root that
could increase the relevant coordinate is the final root, so the whole
retained facet lies on a low-color outer face.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A valid Kuhn vertex remains zero where its base is zero and every
included root has nonpositive contribution. -/
theorem kuhnVertex_zero_of_nonpos_roots {d q : ℕ}
    (c : Cell d q) (k j : Fin (d + 1))
    (hbase : c.base j = 0)
    (hroot : ∀ l : Fin d, l.val < k.val → root (c.perm l) j ≤ 0) :
    (c.vertex k).1 j = 0 := by
  have hoff : voff c.perm k j ≤ 0 := by
    unfold voff
    apply Finset.sum_nonpos
    intro l hl
    exact hroot l (Finset.mem_filter.mp hl).2
  have hv := c.vertex_val k j
  have hvalid := c.valid k j
  omega

/-- When the last-facet predecessor is unavailable, all retained vertices
have zero in the low coordinate of the final simple root. -/
theorem kuhnLastFacet_zero_of_not_down_valid {d q : ℕ}
    (c : Cell (d + 1) q) (hdown : ¬ DownValid c) :
    ∀ v ∈ facetVerts c (Fin.last (d + 1)),
      v.1 ((c.perm (Fin.last d)).castSucc) = 0 := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
  have hklast : k ≠ Fin.last (d + 1) := (Finset.mem_erase.mp hk).1
  have hkbound : k.val ≤ d := by
    have := k.isLt
    have hne : k.val ≠ d + 1 := by
      intro heq
      exact hklast (Fin.ext (by simpa using heq))
    omega
  let a : Fin (d + 1) := c.perm (Fin.last d)
  let j : Fin (d + 2) := a.castSucc
  have hbase : c.base j = 0 := by
    have hnot : ¬ 1 ≤ c.base j := hdown
    omega
  apply kuhnVertex_zero_of_nonpos_roots c k j hbase
  intro l hlt
  have hlne : l ≠ Fin.last d := by
    intro heq
    have hlval : l.val = d := by rw [heq, Fin.val_last]
    omega
  have hper : c.perm l ≠ a := by
    intro heq
    exact hlne (c.perm.injective heq)
  have hcoord : j ≠ (c.perm l).castSucc := by
    intro heq
    exact hper (Fin.castSucc_inj.mp heq).symm
  simp only [root, if_neg hcoord]
  split_ifs <;> omega

/-- A last facet with no predecessor cannot be a properly colored Sperner
door, since its common zero coordinate is a low color. -/
theorem kuhnLastFacet_not_door_of_not_down_valid {d q : ℕ}
    (C : SpernerColoring (d + 1) q) (c : Cell (d + 1) q)
    (hdown : ¬ DownValid c) :
    ¬ SpernerND.isDoor C.color (facetVerts c (Fin.last (d + 1))) := by
  intro hdoor
  have hz := kuhnLastFacet_zero_of_not_down_valid c hdown
  have heq := spernerDoor_zero_coordinate_eq_last C
    (facetVerts c (Fin.last (d + 1))) hdoor
    (c.perm (Fin.last d)).castSucc hz
  exact Fin.castSucc_ne_last _ heq

end FairDivision.FE
