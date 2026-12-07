import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropCell

/-!
# Remaining higher vertices are embedded lower vertices

The extracted lower cell has exactly the retained vertex chain of the
higher boundary cell, point by point.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every retained upper vertex is the face embedding of the matching
vertex of the extracted lower cell. -/
theorem kuhnFaceDropCell_vertex {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0)
    (k : Fin (d + 2)) :
    c.vertex k.succ = kuhnFaceEmbed ((kuhnFaceDropCell c hface).vertex k) := by
  have hmem : c.vertex k.succ ∈ facetVerts c 0 := by
    change c.vertex k.succ ∈
      (Finset.univ.erase (0 : Fin (d + 3))).image c.vertex
    exact Finset.mem_image.mpr ⟨k.succ,
      Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩, rfl⟩
  have hlast := hface _ hmem
  have hperm := kuhnFaceLiftPerm_drop c
    (kuhnBoundaryZeroFacet_first_root_last c hface)
  apply Pt.ext
  funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · have hupper := c.vertex_val k.succ i.castSucc
    have hstart := c.vertex_val (1 : Fin (d + 3)) i.castSucc
    have hlower := (kuhnFaceDropCell c hface).vertex_val k i
    change (((kuhnFaceDropCell c hface).vertex k).1 i : ℤ) =
      ((c.vertex 1).1 i.castSucc : ℤ) + voff (kuhnFaceDropPerm c) k i at hlower
    rw [← hperm, kuhnFaceLiftOffset_castSucc] at hupper
    rw [← hperm, voff_one, kuhnFaceLiftPerm_zero] at hstart
    simp only [kuhnFaceEmbed_castSucc]
    change ((c.vertex k.succ).1 i.castSucc : ℕ) =
      ((kuhnFaceDropCell c hface).vertex k).1 i
    omega
  · simpa only [kuhnFaceEmbed_last] using hlast

end FairDivision.FE
