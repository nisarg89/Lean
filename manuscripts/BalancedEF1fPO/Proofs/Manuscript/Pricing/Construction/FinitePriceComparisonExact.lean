import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteEdgeSlackComparison
import FairDivision.Computation.Optimization.Prices.CommonWitnessIntervalsExact

/-!
# Finite-slack price comparison under exact balance

When `n ∣ m`, both comparison endpoints delete a real item. Every
remaining bundle therefore has the same cardinality, so the row-potential
charge cancels exactly. The assigned-edge slack contributes only `δ`.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The exact-balance weighted fairness residual is bounded by the
mandatory-deletion price gap plus the finite duality gap. -/
theorem weighted_fairnessResidual_le_exact_price_gap_with_slack
    {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (δ : ℝ)
    (hgap : balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional A.1) ≤ δ)
    (i j : Fin n) (hα : 0 ≤ α i) :
    α i * fairnessResidual hn hmn v A i j ≤
      exactPriceLower p (bundle A.1 j) -
        exactPriceUpper p (bundle A.1 i) + δ := by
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
  have hcomp := weightedResidual_le_remainingPriceGap_with_slack
    hn hmn v α ξ p A i j (some c) (some g)
      hcAllowed hgAllowed hα hd δ hgap
  rw [hCcard, hGcard, hCprice, hGprice] at hcomp
  have hraw : α i * fairnessResidual hn hmn v A i j ≤
      ((∑ x ∈ bundle A.1 j, p x) -
        (bundle A.1 j).sup' hY p) -
      ((∑ x ∈ bundle A.1 i, p x) -
        (bundle A.1 i).inf' hX p) + δ := by
    dsimp [X, Y] at hcomp ⊢
    linarith
  change α i * fairnessResidual hn hmn v A i j ≤
    exactPriceLower p Y - exactPriceUpper p X + δ
  unfold exactPriceLower exactPriceUpper
  rw [dif_pos hY, dif_pos hX]
  simpa only [X, Y] using hraw

/-- Signed interlacing of exact-balance witnesses yields a common price
potential and a comparison error of at most `δ`. -/
theorem exists_common_finite_price_comparison_exact {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (B : Fin n → BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (hα : ∀ i, 0 ≤ α i)
    (δ : ℝ)
    (hGap : ∀ a : Fin n, balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional (B a).1) ≤ δ)
    (hPos : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k) :
    ∃ β : Fin n → ℝ, ∀ a i j : Fin n,
      α i * fairnessResidual hn hmn v (B a) i j ≤
        β j - β i + δ := by
  obtain ⟨β, hβ⟩ := exists_common_witness_price_intervals_exact
    hn hmn hmod p B hPos hNeg
  refine ⟨β, ?_⟩
  intro a i j
  have hprice := weighted_fairnessResidual_le_exact_price_gap_with_slack
    hn hmn hmod v α ξ p (B a) hd δ (hGap a) i j (hα i)
  have hLj := (hβ a j).1
  have hUi := (hβ a i).2
  linarith

end FairDivision.FE
