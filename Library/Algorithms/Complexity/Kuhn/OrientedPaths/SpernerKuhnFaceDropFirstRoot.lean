import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftDoor

/-!
# First root of a boundary Kuhn cell

If every vertex of a higher cell's zero facet lies on the face opposite
the final barycentric coordinate, its first root must be the final simple
root. This is the first step toward reconstructing the lower cell.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A zero-facet face condition forces the higher permutation's first root
to be the final root. -/
theorem kuhnBoundaryZeroFacet_first_root_last {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0) :
    c.perm 0 = Fin.last (d + 1) := by
  have hmem (k : Fin (d + 3)) (hk : k ≠ 0) :
      c.vertex k ∈ facetVerts c 0 := by
    change c.vertex k ∈ (Finset.univ.erase (0 : Fin (d + 3))).image c.vertex
    exact Finset.mem_image.mpr ⟨k,
      Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩
  have h1 : (c.vertex 1).1 (Fin.last (d + 2)) = 0 :=
    hface _ (hmem 1 (by norm_num))
  have hL : (c.vertex (Fin.last (d + 2))).1 (Fin.last (d + 2)) = 0 :=
    hface _ (hmem (Fin.last (d + 2)) (by simp))
  have hb := c.vertex_val (Fin.last (d + 2)) (Fin.last (d + 2))
  rw [voff_last_eq_sum_root, sum_root] at hb
  have hbase : c.base (Fin.last (d + 2)) = 1 := by
    simp [hL] at hb
    omega
  have hf := c.vertex_val (1 : Fin (d + 3)) (Fin.last (d + 2))
  rw [voff_one, root_apply] at hf
  have hperm : (c.perm 0).val = d + 1 := by
    simp [h1, hbase, Fin.val_last] at hf
    have hlt := (c.perm 0).isLt
    omega
  apply Fin.ext
  simpa [Fin.val_last] using hperm

end FairDivision.FE
