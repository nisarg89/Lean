import FairDivision.Computation.Optimization.Convexity.SwapBundles
import FairDivision.Computation.Optimization.Flow.IntegralOptimum

/-!
# Weighted-welfare change under a bundle swap

Only the two exchanged agents' utility terms change. The resulting identity
is the algebraic input to the KKM boundary comparison.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

private theorem sum_sub_eq_two {ι : Type*} [Fintype ι]
    (i j : ι) (hij : i ≠ j) (f g : ι → ℝ)
    (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    (∑ k : ι, f k) - (∑ k : ι, g k) =
      (f i - g i) + (f j - g j) := by
  classical
  have hpoint (k : ι) :
      f k - g k = if k = i then f i - g i
        else if k = j then f j - g j else 0 := by
    by_cases hki : k = i
    · subst k
      simp
    by_cases hkj : k = j
    · subst k
      simp [hij.symm]
    · simp [hki, hkj, hrest k hki hkj]
  calc
    (∑ k : ι, f k) - (∑ k : ι, g k) =
        ∑ k : ι, (f k - g k) := by rw [Finset.sum_sub_distrib]
    _ = ∑ k : ι,
        if k = i then f i - g i
        else if k = j then f j - g j else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          exact hpoint k
    _ = (∑ k : ι, if k = i then f i - g i else 0) +
          (∑ k : ι, if k = j then f j - g j else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hki : k = i
          · subst k
            simp [hij]
          · simp [hki]
    _ = (f i - g i) + (f j - g j) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The welfare gain from exchanging bundles is the sum of the two agents'
weighted utility changes. -/
theorem weightedWelfare_swapBundles {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) (i j : Fin n) (hij : i ≠ j) :
    weightedWelfare v α (integralFractional (swapBundles A i j)) -
      weightedWelfare v α (integralFractional A) =
        α i * (additiveValue v i (bundle A j) -
          additiveValue v i (bundle A i)) +
        α j * (additiveValue v j (bundle A i) -
          additiveValue v j (bundle A j)) := by
  have hrest (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
      α k * additiveValue v k (bundle (swapBundles A i j) k) =
        α k * additiveValue v k (bundle A k) := by
    rw [bundle_swapBundles_other A i j k hki hkj]
  simp only [weightedWelfare, fractionalValue_integral]
  rw [sum_sub_eq_two i j hij
    (fun k => α k * additiveValue v k (bundle (swapBundles A i j) k))
    (fun k => α k * additiveValue v k (bundle A k)) hrest]
  rw [bundle_swapBundles_left, bundle_swapBundles_right]
  ring

end FairDivision.Optimization
