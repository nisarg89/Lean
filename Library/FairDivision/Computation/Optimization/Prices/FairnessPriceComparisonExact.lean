import FairDivision.Computation.Optimization.Convexity.RemainingBundleDual

/-!
# Exact-balance fairness comparison

When the item count is divisible by the agent count, every bundle has the
same nonzero size and both comparison removals are actual items. Their
remaining row-potential charges cancel exactly.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem weighted_fairnessResidual_le_exact_price_gap
    {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A.1))
    (i j : Fin n) (hα : 0 ≤ α i) :
    α i * fairnessResidual hn hmn v A i j ≤
      ((∑ x ∈ bundle A.1 j, p x) -
        (bundle A.1 j).sup'
          (balanced_bundle_nonempty hn hmn A.1 A.2 j) p) -
      ((∑ x ∈ bundle A.1 i, p x) -
        (bundle A.1 i).inf'
          (balanced_bundle_nonempty hn hmn A.1 A.2 i) p) := by
  let X := bundle A.1 i
  let Y := bundle A.1 j
  have hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 i
  have hY : Y.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 j
  have hcard (a : Fin n) : (bundle A.1 a).card = m / n := by
    rcases A.2 a with h | h
    · exact h
    · simpa [upperSize, hmod] using h
  obtain ⟨c, hc, hcprice⟩ := Finset.exists_mem_eq_inf' hX p
  obtain ⟨g, hg, hgprice⟩ := Finset.exists_mem_eq_sup' hY p
  have hcAllowed : IsAllowedRemoval A i (some c) := hc
  have hgAllowed : IsAllowedRemoval A j (some g) := hg
  have hCcard : (bundleAfterRemoval A i (some c)).card = m / n - 1 := by
    change (X.erase c).card = m / n - 1
    rw [Finset.card_erase_of_mem hc]
    exact congrArg (fun t : ℕ => t - 1) (hcard i)
  have hGcard : (bundleAfterRemoval A j (some g)).card = m / n - 1 := by
    change (Y.erase g).card = m / n - 1
    rw [Finset.card_erase_of_mem hg]
    exact congrArg (fun t : ℕ => t - 1) (hcard j)
  have hCprice : (∑ x ∈ bundleAfterRemoval A i (some c), p x) =
      (∑ x ∈ X, p x) - X.inf' hX p := by
    have h := sum_bundleAfterRemoval A i (some c) hcAllowed p
    simpa [removalValue, hcprice] using h
  have hGprice : (∑ x ∈ bundleAfterRemoval A j (some g), p x) =
      (∑ x ∈ Y, p x) - Y.sup' hY p := by
    have h := sum_bundleAfterRemoval A j (some g) hgAllowed p
    simpa [removalValue, hgprice] using h
  have htight := (complementary_slackness v α ξ p A.1 A.2 hd heq).1 i
  have hgap := weightedResidual_le_remainingPriceGap
    hn hmn v α ξ p A i j (some c) (some g)
      hcAllowed hgAllowed hα hd htight
  rw [hCcard, hGcard, hCprice, hGprice] at hgap
  dsimp [X, Y] at hgap ⊢
  linarith

end FairDivision.Optimization
