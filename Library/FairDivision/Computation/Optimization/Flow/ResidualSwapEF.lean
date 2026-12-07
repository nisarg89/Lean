import FairDivision.Computation.Optimization.Flow.ResidualEF11

/-!
# Exact-balance swap envy-freeness from the residual

When `n ∣ m`, no private zero comparison items are present. The corrected
residual uses an actual item of minimum own value and an actual item of
maximum target value. If the raw envy is positive, deleting these two
items removes envy; exchanging them improves the comparison further.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem bundle_disjoint_of_ne {n m : ℕ}
    (A : Allocation n m) (i j : Fin n) (hij : i ≠ j) :
    Disjoint (bundle A i) (bundle A j) := by
  apply Finset.disjoint_left.mpr
  intro g hgi hgj
  have hi : A g = i := by simpa [bundle] using hgi
  have hj : A g = j := by simpa [bundle] using hgj
  exact hij (hi.symm.trans hj)

private theorem additiveValue_insert_erase {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (i : Fin n)
    (X : Finset (Fin m)) (h g : Fin m)
    (hh : h ∈ X) (hg : g ∉ X) :
    additiveValue v i (insert g (X.erase h)) =
      additiveValue v i X - v i h + v i g := by
  have hgn : g ∉ X.erase h := by
    intro hg'
    exact hg (Finset.mem_erase.mp hg').2
  unfold additiveValue
  rw [Finset.sum_insert hgn]
  have herase := Finset.sum_erase_add X (v i) hh
  linarith

/-- A nonpositive residual gives the paper's two-post-swap-bundle
comparison in the exactly balanced case. -/
theorem swapEF_pair_of_fairnessResidual_nonpos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hdiv : n ∣ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n)
    (hres : fairnessResidual hn hmn v A i j ≤ 0) :
    additiveValue v i (bundle A.1 j) ≤
      additiveValue v i (bundle A.1 i) ∨
    ∃ h ∈ bundle A.1 i, ∃ g ∈ bundle A.1 j,
      additiveValue v i (insert g ((bundle A.1 i).erase h)) ≥
        additiveValue v i (insert h ((bundle A.1 j).erase g)) := by
  let e := rawEnvy v A.1 i j
  let t := e + comparisonMin hn hmn (v i) A i -
    comparisonMax hn hmn (v i) A j
  by_cases he0 : e ≤ 0
  · left
    unfold e rawEnvy at he0
    linarith
  right
  have hepos : 0 < e := lt_of_not_ge he0
  have ht0 : t ≤ 0 := by
    have het : ¬e ≤ t := by
      intro hle
      have heq : min e t = e := min_eq_left hle
      change min e t ≤ 0 at hres
      rw [heq] at hres
      linarith
    have hte : t ≤ e := le_of_lt (lt_of_not_ge het)
    change min e t ≤ 0 at hres
    rw [min_eq_right hte] at hres
    exact hres
  have hmod : m % n = 0 := Nat.mod_eq_zero_of_dvd hdiv
  let Xi := bundle A.1 i
  let Xj := bundle A.1 j
  let hXi : Xi.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 i
  let hXj : Xj.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 j
  obtain ⟨h, hh, hhval⟩ := Finset.exists_mem_eq_inf' hXi (v i)
  obtain ⟨g, hg, hgval⟩ := Finset.exists_mem_eq_sup' hXj (v i)
  have hmin : comparisonMin hn hmn (v i) A i = v i h := by
    simp [comparisonMin, hmod, Xi, hhval]
  have hmax : comparisonMax hn hmn (v i) A j = v i g := by
    simp [comparisonMax, hmod, Xj, hgval]
  have hij : i ≠ j := by
    intro hEq
    subst j
    unfold e rawEnvy at hepos
    simp at hepos
  have hdisj := bundle_disjoint_of_ne A.1 i j hij
  have hgnot : g ∉ Xi := by
    intro hgi
    exact (Finset.disjoint_left.mp hdisj) hgi hg
  have hhnot : h ∉ Xj := by
    intro hhj
    exact (Finset.disjoint_left.mp hdisj) hh hhj
  have hnewOwn := additiveValue_insert_erase v i Xi h g hh hgnot
  have hnewTarget := additiveValue_insert_erase v i Xj g h hg hhnot
  refine ⟨h, hh, g, hg, ?_⟩
  rw [hnewOwn, hnewTarget]
  unfold t e rawEnvy at ht0 hepos
  rw [hmin, hmax] at ht0
  linarith

/-- Nonpositive residuals imply swap envy-freeness when the item count is
divisible by the agent count. -/
theorem swapEF_of_fairnessResidual_nonpos {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hdiv : n ∣ m)
    (v : Fin n → Fin m → ℝ)
    (A : BalancedAllocation n m)
    (hres : ∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ 0) :
    IsSwapEF v A.1 := by
  intro i j
  exact swapEF_pair_of_fairnessResidual_nonpos
    hn hmn hdiv v A i j (hres i j)

end FairDivision.Optimization
