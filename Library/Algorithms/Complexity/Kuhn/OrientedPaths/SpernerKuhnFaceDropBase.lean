import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropPerm

/-! Recovering the lower base point from a higher boundary cell. -/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The old coordinates of the higher cell's first retained vertex. -/
def kuhnFaceDropBase {d q : ℕ}
    (c : Cell (d + 2) q) : Fin (d + 2) → ℕ :=
  fun i => (c.vertex 1).1 i.castSucc

/-- On the top-color-zero face, the extracted base has exactly the
original total barycentric mass. -/
theorem kuhnFaceDropBase_sum {d q : ℕ}
    (c : Cell (d + 2) q)
    (hface : ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 2)) = 0) :
    ∑ i, kuhnFaceDropBase c i = q := by
  have hmem : c.vertex 1 ∈ facetVerts c 0 := by
    change c.vertex 1 ∈ (Finset.univ.erase (0 : Fin (d + 3))).image c.vertex
    exact Finset.mem_image.mpr ⟨1,
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_univ _⟩, rfl⟩
  have hz := hface _ hmem
  have hs := (c.vertex 1).2
  rw [Fin.sum_univ_castSucc] at hs
  simp only [hz, add_zero] at hs
  exact hs

end FairDivision.FE
