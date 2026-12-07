import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftVertex

/-!
# The lower cell is the zero facet of its higher Kuhn lift

This exact finite vertex-set identity is the geometric incidence bridge
for the recursive boundary-door routing graph.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The new base vertex is one unit outside the old top-color-zero face. -/
theorem kuhnFaceLiftCell_vertex_zero_last {d q : ℕ}
    (c : Cell (d + 1) q) :
    ((kuhnFaceLiftCell c).vertex 0).1 (Fin.last (d + 2)) = 1 := by
  rw [vertex_zero]
  exact kuhnFaceLiftBase_last c

/-- Dropping the new first vertex of the lifted cell gives exactly the
zero-extended lower cell's vertex set. -/
theorem kuhnFaceLiftCell_facet_zero {d q : ℕ}
    (c : Cell (d + 1) q) :
    facetVerts (kuhnFaceLiftCell c) 0 =
      c.simplexVerts.image kuhnFaceEmbed := by
  ext p
  constructor
  · intro hp
    change p ∈ (Finset.univ.erase (0 : Fin (d + 3))).image
      (kuhnFaceLiftCell c).vertex at hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    simp [Cell.simplexVerts, kuhnFaceLiftCell_vertex_succ]
  · intro hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    change v ∈ Finset.univ.image c.vertex at hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    change kuhnFaceEmbed (c.vertex j) ∈
      (Finset.univ.erase (0 : Fin (d + 3))).image
        (kuhnFaceLiftCell c).vertex
    apply Finset.mem_image.mpr
    refine ⟨j.succ, ?_, ?_⟩
    · simp
    · exact kuhnFaceLiftCell_vertex_succ c j

end FairDivision.FE
