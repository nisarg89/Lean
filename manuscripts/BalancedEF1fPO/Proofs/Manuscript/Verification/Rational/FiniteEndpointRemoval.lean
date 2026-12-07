import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.FiniteCommonPriceIntervals
import FairDivision.Computation.Optimization.Convexity.EndpointRemovalRealization

/-!
# Realizing FE finite-threshold spending endpoints

The private zero is chosen in a short own bundle only when `-δ ≤ ξᵢ`.
This is the Section 4 change to the Section 3 extremal-price selection.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

theorem exists_finite_upper_price_removal
    {α : Type*} [DecidableEq α]
    (r : ℕ) (δ ξ : ℝ) (u : α → ℝ) (X : Finset α)
    (hX : X.Nonempty) :
    ∃ o : Option α,
      (∀ g, o = some g → g ∈ X) ∧
      (o = none → X.card = r ∧ -δ ≤ ξ) ∧
      optionPadPrice u o =
        (if X.card = r ∧ -δ ≤ ξ then min 0 (X.inf' hX u)
          else X.inf' hX u) := by
  obtain ⟨g, hg, hgeq⟩ := Finset.exists_mem_eq_inf' hX u
  by_cases hclip : X.card = r ∧ -δ ≤ ξ
  · by_cases hneg : X.inf' hX u ≤ 0
    · refine ⟨some g, ?_, ?_, ?_⟩
      · intro a ha
        have : g = a := Option.some.inj ha
        simpa [← this] using hg
      · intro h
        cases h
      · have hnegg : u g ≤ 0 := by simpa [hgeq] using hneg
        simp [optionPadPrice, hclip, hgeq, hnegg]
    · refine ⟨none, ?_, ?_, ?_⟩
      · intro a ha
        cases ha
      · intro _
        exact hclip
      · have hpos : 0 ≤ X.inf' hX u := le_of_lt (lt_of_not_ge hneg)
        simp [optionPadPrice, hclip, min_eq_left hpos]
  · refine ⟨some g, ?_, ?_, ?_⟩
    · intro a ha
      have : g = a := Option.some.inj ha
      simpa [← this] using hg
    · intro h
      cases h
    · simp [optionPadPrice, hclip, hgeq]


/-- The finite lower and upper price endpoints are realized by allowed
comparison removals, with no own deletion only above `-δ`. -/
theorem exists_finite_endpoint_removals_of_nonzero_remainder {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (p : Fin m → ℝ) (δ : ℝ) (ξ : Fin n → ℝ)
    (A : BalancedAllocation n m) (i j : Fin n) :
    ∃ c g : Option (Fin m),
      IsAllowedRemoval A i c ∧ IsAllowedRemoval A j g ∧
      (∑ x ∈ bundleAfterRemoval A j g, p x) =
        priceLowerEndpoint (m / n) p (bundle A.1 j) ∧
      (∑ x ∈ bundleAfterRemoval A i c, p x) =
        finitePriceUpperEndpoint (m / n) δ (ξ i) p (bundle A.1 i) ∧
      (c = none → -δ ≤ ξ i) := by
  let X := bundle A.1 i
  let Y := bundle A.1 j
  have hX : X.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 i
  have hY : Y.Nonempty := balanced_bundle_nonempty hn hmn A.1 A.2 j
  obtain ⟨g, hgmem, hgnone, hgprice⟩ :=
    exists_lower_price_removal (m / n) p Y hY
  obtain ⟨c, hcmem, hcnone, hcprice⟩ :=
    exists_finite_upper_price_removal (m / n) δ (ξ i) p X hX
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
          (if X.card = m / n ∧ -δ ≤ ξ i then min 0 (X.inf' hX p)
            else X.inf' hX p) := by
          rw [show removalValue p c =
            (if X.card = m / n ∧ -δ ≤ ξ i then min 0 (X.inf' hX p)
              else X.inf' hX p) from hcprice]
      _ = finitePriceUpperEndpoint (m / n) δ (ξ i) p X := by
          simp [finitePriceUpperEndpoint, hX]
  · intro hc0
    exact (hcnone hc0).2

end FairDivision.FE
