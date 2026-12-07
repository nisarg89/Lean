import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStage

/-!
# Finite path slack accounting

A path that visits each agent at most once spends at most twice the total
dual slack in its adjacent-edge comparisons. This isolates the counting
argument from the expanded-market index coding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Adjacent comparisons along an injective finite path count each
nonnegative vertex slack at most twice. -/
theorem adjacentSlack_sum_le_double_total {A T : ℕ}
    (s : Fin A → ℝ) (path : ℕ → Fin A)
    (hs : ∀ j, 0 ≤ s j)
    (hinj : Set.InjOn path (Finset.range (T + 1))) :
    (∑ t ∈ Finset.range T, (s (path t) + s (path (t + 1)))) ≤
      2 * (∑ j : Fin A, s j) := by
  classical
  let P : ℝ := ∑ t ∈ Finset.range (T + 1), s (path t)
  have hleft : (∑ t ∈ Finset.range T, s (path t)) ≤ P := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega))
      (by intro t _ _; exact hs (path t))
  have hshift : ∀ m : ℕ,
      (∑ t ∈ Finset.range m, s (path (t + 1))) + s (path 0) =
        ∑ t ∈ Finset.range (m + 1), s (path t) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
  have hright : (∑ t ∈ Finset.range T, s (path (t + 1))) ≤ P := by
    have hh := hshift T
    dsimp [P]
    linarith [hs (path 0)]
  have himage : P = ∑ j ∈ (Finset.range (T + 1)).image path, s j := by
    dsimp [P]
    rw [Finset.sum_image hinj]
  have htotal : P ≤ ∑ j : Fin A, s j := by
    rw [himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _)
      (by intro j _ _; exact hs j)
  rw [Finset.sum_add_distrib]
  linarith

end FairDivision.FE.Hardness
