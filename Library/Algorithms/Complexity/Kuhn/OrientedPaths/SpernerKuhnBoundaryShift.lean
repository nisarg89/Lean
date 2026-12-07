import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryRoot

/-!
# The failed zero-facet shift lies on the top-color face

Every simple root has nonpositive contribution at the last barycentric
coordinate. If the reflected zero-facet vertex is invalid, the first
retained vertex already has last coordinate zero; all later retained
vertices therefore do too. This identifies the recursive boundary face.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Every root weakly decreases the final barycentric coordinate. -/
theorem kuhnRoot_last_nonpos {d : ℕ}
    (r : Fin (d + 1)) :
    root r (Fin.last (d + 1)) ≤ 0 := by
  have hne : (Fin.last (d + 1) : Fin (d + 2)) ≠ r.castSucc :=
    (Fin.castSucc_ne_last r).symm
  simp only [root, if_neg hne]
  split_ifs <;> omega

/-- Along a Kuhn cell, the final coordinate never increases. -/
theorem kuhnVertex_last_antitone {d q : ℕ}
    (c : Cell (d + 1) q) (k l : Fin (d + 2))
    (hkl : k.val ≤ l.val) :
    (c.vertex l).1 (Fin.last (d + 1)) ≤
      (c.vertex k).1 (Fin.last (d + 1)) := by
  have hsub :
      (Finset.univ.filter (fun r : Fin (d + 1) => r.val < k.val)) ⊆
        Finset.univ.filter (fun r : Fin (d + 1) => r.val < l.val) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    omega
  have hsum : voff c.perm l (Fin.last (d + 1)) ≤
      voff c.perm k (Fin.last (d + 1)) := by
    unfold voff
    apply Finset.sum_le_sum_of_subset_of_nonpos hsub
    intro r _ _
    exact kuhnRoot_last_nonpos (c.perm r)
  have hk := c.vertex_val k (Fin.last (d + 1))
  have hl := c.vertex_val l (Fin.last (d + 1))
  omega

/-- Failure of the zero-facet shift forces its first retained vertex to
have zero last coordinate. -/
theorem kuhnVertex_one_last_zero_of_not_shift_valid {d q : ℕ}
    (c : Cell (d + 1) q) (hshift : ¬ ShiftValid c) :
    (c.vertex 1).1 (Fin.last (d + 1)) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hshift
  have hlast_ne_zero : (Fin.last (d + 1) : Fin (d + 2)) ≠ 0 := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  by_cases hzero : i = 0
  · subst i
    simp only [ShiftValid, if_pos rfl, if_neg hlast_ne_zero.symm] at hi
    omega
  by_cases hlast : i = Fin.last (d + 1)
  · subst i
    simp only [ShiftValid, if_neg hlast_ne_zero, if_pos rfl] at hi
    omega
  · simp only [ShiftValid, if_neg hzero, if_neg hlast, sub_zero, add_zero] at hi
    omega

/-- A zero facet without a shifted neighbor lies entirely on the face
opposite the top color. -/
theorem kuhnZeroFacet_zero_of_not_shift_valid {d q : ℕ}
    (c : Cell (d + 1) q) (hshift : ¬ ShiftValid c) :
    ∀ v ∈ facetVerts c 0, v.1 (Fin.last (d + 1)) = 0 := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
  have hkzero : k ≠ 0 := (Finset.mem_erase.mp hk).1
  have hge : 1 ≤ k.val := by
    have hne : k.val ≠ 0 := by
      intro heq
      exact hkzero (Fin.ext (by simpa using heq))
    omega
  have hle := kuhnVertex_last_antitone c 1 k hge
  have hfirst := kuhnVertex_one_last_zero_of_not_shift_valid c hshift
  omega

end FairDivision.FE
