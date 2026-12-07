import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryShift

/-!
# A failed middle-facet flip lies on a low-color face

The two swapped simple roots are the only directions that can affect the
coordinate where the reflected vertex becomes negative. Their contributions
cancel on every vertex of the retained facet.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The support of a simple root at a fixed coordinate is concentrated in
the two adjacent root labels. -/
private theorem root_at_middle_coordinate {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1)))
    (a b l : Fin (d + 1)) (j : Fin (d + 2))
    (ha : j.val = (σ a).val)
    (hb : j.val = (σ b).val + 1) :
    root (σ l) j =
      (if l = a then (1 : ℤ) else 0) - (if l = b then 1 else 0) := by
  rw [root_apply]
  have hfirst : (j.val = (σ l).val) ↔ l = a := by
    constructor
    · intro h
      apply σ.injective
      exact Fin.ext (h.symm.trans ha)
    · rintro rfl
      exact ha
  have hsecond : (j.val = (σ l).val + 1) ↔ l = b := by
    constructor
    · intro h
      apply σ.injective
      apply Fin.ext
      omega
    · rintro rfl
      exact hb
  simp only [hfirst, hsecond]

/-- When adjacent root labels cancel, all vertices except the dropped
middle vertex have zero offset in their common coordinate. -/
private theorem voff_middle_cancel {d : ℕ}
    (σ : Equiv.Perm (Fin (d + 1)))
    (m : Fin (d + 2)) (hm0 : 0 < m.val) (hmn : m.val < d + 1)
    (j : Fin (d + 2))
    (ha : j.val = (σ ⟨m.val - 1, by omega⟩).val)
    (hb : j.val = (σ ⟨m.val, hmn⟩).val + 1)
    (k : Fin (d + 2)) (hk : k ≠ m) :
    voff σ k j = 0 := by
  let a : Fin (d + 1) := ⟨m.val - 1, by omega⟩
  let b : Fin (d + 1) := ⟨m.val, hmn⟩
  let s : Finset (Fin (d + 1)) :=
    Finset.univ.filter (fun l => l.val < k.val)
  have hterm (l : Fin (d + 1)) :
      root (σ l) j =
        (if l = a then (1 : ℤ) else 0) - (if l = b then 1 else 0) := by
    exact root_at_middle_coordinate σ a b l j ha hb
  have hsumA : (∑ l ∈ s, if l = a then (1 : ℤ) else 0) =
      if a.val < k.val then 1 else 0 := by
    simp [s]
  have hsumB : (∑ l ∈ s, if l = b then (1 : ℤ) else 0) =
      if b.val < k.val then 1 else 0 := by
    simp [s]
  have hkm : k.val ≠ m.val := by
    intro h
    exact hk (Fin.ext h)
  calc
    voff σ k j = ∑ l ∈ s, root (σ l) j := rfl
    _ = ∑ l ∈ s,
          ((if l = a then (1 : ℤ) else 0) -
            (if l = b then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro l _
          exact hterm l
    _ = (if a.val < k.val then (1 : ℤ) else 0) -
        (if b.val < k.val then 1 else 0) := by
          rw [Finset.sum_sub_distrib, hsumA, hsumB]
    _ = 0 := by
          simp only [a, b]
          split_ifs <;> omega


/-- If the reflected middle vertex leaves the nonnegative simplex, the
retained facet has zero in a low barycentric coordinate. -/
theorem kuhnMiddleFacet_zero_of_not_flip_valid {d q : ℕ}
    (c : Cell (d + 1) q) (m : Fin (d + 2))
    (hm0 : 0 < m.val) (hmn : m.val < d + 1)
    (hbad : ¬ ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmn) m i) :
    ∃ j : Fin (d + 2), j ≠ Fin.last (d + 1) ∧
      ∀ v ∈ facetVerts c m, v.1 j = 0 := by
  let a : Fin (d + 1) := ⟨m.val - 1, by omega⟩
  let b : Fin (d + 1) := ⟨m.val, hmn⟩
  have hasucc : a.succ = m := Fin.ext (by simp [a]; omega)
  have hbcast : b.castSucc = m := Fin.ext (by simp [b])
  have hane : a.castSucc ≠ m := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castSucc] at hval
    dsimp [a] at hval
    omega
  have hswap : flipPerm c.perm m hm0 hmn a = c.perm b := by
    change (c.perm * Equiv.swap a b) a = c.perm b
    simp
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  have hneg : (c.base j : ℤ) +
      voff (flipPerm c.perm m hm0 hmn) m j < 0 := by omega
  have hflipstep := voff_step (flipPerm c.perm m hm0 hmn) a j
  rw [hasucc, hswap] at hflipstep
  have hbeforeeq := congrFun
    (voff_flipPerm_eq c.perm m hm0 hmn a.castSucc hane) j
  rw [hbeforeeq] at hflipstep
  have hbefore := c.valid a.castSucc j
  have hrootbounds (r : Fin (d + 1)) :
      -1 ≤ root r j ∧ root r j ≤ 1 := by
    rw [root_apply]
    split_ifs <;> omega
  have hrootb : root (c.perm b) j = -1 := by
    have hbound := (hrootbounds (c.perm b)).1
    omega
  have hbeforezero : (c.base j : ℤ) + voff c.perm a.castSucc j = 0 := by
    omega
  have hstepa := voff_step c.perm a j
  rw [hasucc] at hstepa
  have hstepb := voff_step c.perm b j
  rw [hbcast] at hstepb
  have hafter := c.valid b.succ j
  have hroota : root (c.perm a) j = 1 := by
    have hbound := (hrootbounds (c.perm a)).2
    omega
  have ha : j.val = (c.perm a).val := by
    rw [root_apply] at hroota
    split_ifs at hroota <;> omega
  have hb : j.val = (c.perm b).val + 1 := by
    rw [root_apply] at hrootb
    split_ifs at hrootb <;> omega
  have hbeforeoffset : voff c.perm a.castSucc j = 0 :=
    voff_middle_cancel c.perm m hm0 hmn j ha hb a.castSucc hane
  have hbase : c.base j = 0 := by
    omega
  refine ⟨j, ?_, ?_⟩
  · intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_last] at hval
    have hjbound := (c.perm a).isLt
    omega
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
    have hoff : voff c.perm k j = 0 :=
      voff_middle_cancel c.perm m hm0 hmn j ha hb k hkm
    have hvertex := c.vertex_val k j
    omega

/-- The local middle-facet neighbor operation cannot fail on a Sperner
door: a failed flip leaves that facet on a forbidden low-color face. -/
theorem kuhnMiddleFacet_not_door_of_no_neighbor {d q : ℕ}
    (C : SpernerColoring (d + 1) q)
    (c : Cell (d + 1) q) (m : Fin (d + 2))
    (hm0 : 0 < m.val) (hmn : m.val < d + 1)
    (hnone : kuhnMiddleFacetNeighbor? c m = none) :
    ¬ SpernerND.isDoor C.color (facetVerts c m) := by
  have hbad : ¬ ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmn) m i := by
    intro hv
    have hs := kuhnMiddleFacetNeighbor?_of_valid c m hm0 hmn hv
    rw [hnone] at hs
    cases hs
  obtain ⟨j, hj, hz⟩ :=
    kuhnMiddleFacet_zero_of_not_flip_valid c m hm0 hmn hbad
  intro hdoor
  exact hj (spernerDoor_zero_coordinate_eq_last C (facetVerts c m) hdoor j hz)

end FairDivision.FE
