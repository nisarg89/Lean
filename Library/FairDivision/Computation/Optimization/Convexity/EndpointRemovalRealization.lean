import FairDivision.Computation.Optimization.Prices.PriceExtremeChoices
import FairDivision.Computation.Optimization.Convexity.RemainingBundleDual

/-!
# Realizing the price interval endpoints by allowed removals

In the non-exact-balance case, the private zero marker is available
precisely for short bundles. The extremal price choices therefore give
allowed removals whose remaining price sums are the interval endpoints.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_endpoint_removals_of_nonzero_remainder {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (p : Fin m → ℝ) (ξ : Fin n → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    ∃ c g : Option (Fin m),
      IsAllowedRemoval A i c ∧ IsAllowedRemoval A j g ∧
      (∑ x ∈ bundleAfterRemoval A j g, p x) =
        priceLowerEndpoint (m / n) p (bundle A.1 j) ∧
      (∑ x ∈ bundleAfterRemoval A i c, p x) =
        priceUpperEndpoint (m / n) (ξ i) p (bundle A.1 i) ∧
      (c = none → 0 ≤ ξ i) := by
  let X := bundle A.1 i
  let Y := bundle A.1 j
  have hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 i
  have hY : Y.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 j
  obtain ⟨g, hgmem, hgnone, hgprice⟩ :=
    exists_lower_price_removal (m / n) p Y hY
  obtain ⟨c, hcmem, hcnone, hcprice⟩ :=
    exists_upper_price_removal (m / n) (ξ i) p X hX
  have hgAllowed : IsAllowedRemoval A j g := by
    cases g with
    | none => exact ⟨hmod, hgnone rfl⟩
    | some g => exact hgmem g rfl
  have hcAllowed : IsAllowedRemoval A i c := by
    cases c with
    | none => exact ⟨hmod, (hcnone rfl).1⟩
    | some c => exact hcmem c rfl
  refine ⟨c, g, hcAllowed, hgAllowed, ?_, ?_, ?_⟩
  · have hrem := sum_bundleAfterRemoval A j g hgAllowed p
    calc
      (∑ x ∈ bundleAfterRemoval A j g, p x) =
          (∑ x ∈ Y, p x) - removalValue p g := hrem
      _ = (∑ x ∈ Y, p x) -
          (if Y.card = m / n then max 0 (Y.sup' hY p)
            else Y.sup' hY p) := by
          rw [show removalValue p g =
            (if Y.card = m / n then max 0 (Y.sup' hY p)
              else Y.sup' hY p) from hgprice]
      _ = priceLowerEndpoint (m / n) p Y := by
          simp [priceLowerEndpoint, hY]
  · have hrem := sum_bundleAfterRemoval A i c hcAllowed p
    calc
      (∑ x ∈ bundleAfterRemoval A i c, p x) =
          (∑ x ∈ X, p x) - removalValue p c := hrem
      _ = (∑ x ∈ X, p x) -
          (if X.card = m / n ∧ 0 ≤ ξ i then min 0 (X.inf' hX p)
            else X.inf' hX p) := by
          rw [show removalValue p c =
            (if X.card = m / n ∧ 0 ≤ ξ i then min 0 (X.inf' hX p)
              else X.inf' hX p) from hcprice]
      _ = priceUpperEndpoint (m / n) (ξ i) p X := by
          simp [priceUpperEndpoint, hX]

  · intro hc0
    exact (hcnone hc0).2

end FairDivision.Optimization
