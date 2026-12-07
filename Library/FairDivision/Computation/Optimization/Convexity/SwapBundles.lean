import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# Exchanging complete bundles

Swapping the owners of two agents' bundles preserves completeness and
balancedness, even when the two bundle sizes differ. This is the allocation
comparison used in the KKM boundary estimate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Exchange the bundles of two agents by swapping their labels. -/
def swapBundles {n m : ℕ}
    (A : Allocation n m) (i j : Fin n) : Allocation n m :=
  fun g => Equiv.swap i j (A g)

theorem bundle_swapBundles_left {n m : ℕ}
    (A : Allocation n m) (i j : Fin n) :
    bundle (swapBundles A i j) i = bundle A j := by
  classical
  ext g
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  change Equiv.swap i j (A g) = i ↔ A g = j
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

theorem bundle_swapBundles_right {n m : ℕ}
    (A : Allocation n m) (i j : Fin n) :
    bundle (swapBundles A i j) j = bundle A i := by
  classical
  ext g
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  change Equiv.swap i j (A g) = j ↔ A g = i
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

theorem bundle_swapBundles_other {n m : ℕ}
    (A : Allocation n m) (i j k : Fin n)
    (hki : k ≠ i) (hkj : k ≠ j) :
    bundle (swapBundles A i j) k = bundle A k := by
  classical
  ext g
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
  change Equiv.swap i j (A g) = k ↔ A g = k
  rw [Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Exchanging entire bundles preserves balancedness. -/
theorem swapBundles_balanced {n m : ℕ}
    (A : Allocation n m) (hA : IsBalanced A)
    (i j : Fin n) :
    IsBalanced (swapBundles A i j) := by
  intro k
  by_cases hki : k = i
  · subst k
    rw [bundle_swapBundles_left]
    exact hA j
  by_cases hkj : k = j
  · subst k
    rw [bundle_swapBundles_right]
    exact hA i
  rw [bundle_swapBundles_other A i j k hki hkj]
  exact hA k

end FairDivision.Optimization
