import FairDivision.Computation.Optimization.Prices.CommonPriceIntervals

/-!
# Common price intervals with a finite row-slack threshold

Section 4 changes the own-deletion threshold from `ξ < 0` to
`ξ < -δ`. The signed interlacing argument is otherwise the Section 3
proof: when `ξ < -δ` all bundles are short and both endpoints use real
deletions; in the other case private zero padding gives the optional
own deletion for a short bundle.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The Section 4 upper spending endpoint. A short own bundle uses an
optional nonpositive deletion unless its row potential is below `-δ`. -/
noncomputable def finitePriceUpperEndpoint {α : Type*} [DecidableEq α]
    (r : ℕ) (δ ξ : ℝ) (u : α → ℝ) (X : Finset α) : ℝ :=
  if hX : X.Nonempty then
    (∑ x ∈ X, u x) -
      (if X.card = r ∧ -δ ≤ ξ then min 0 (X.inf' hX u)
        else X.inf' hX u)
  else 0

/-- Signed interlacing makes each lower endpoint no larger than each
finite-threshold upper endpoint. -/
theorem finitePriceLower_le_upper_of_signed_interlace
    {α : Type*} [DecidableEq α]
    (r : ℕ) (δ ξ : ℝ) (u : α → ℝ) (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsize : A.card = r ∨ A.card = r + 1)
    (hBsize : B.card = r ∨ B.card = r + 1)
    (hShort : ξ < -δ → A.card = r ∧ B.card = r)
    (hPos : ∀ k < r,
      finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
        finitePrefixBest u B (k + 1) - finitePrefixBest u B k)
    (hNeg : ∀ k < r,
      finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
        finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k) :
    priceLowerEndpoint r u A ≤
      finitePriceUpperEndpoint r δ ξ u B := by
  by_cases hξ : -δ ≤ ξ
  · have h := signed_interlace_normalized_endpoint
      r u A B hA hB hAsize hBsize hPos hNeg
    simpa [priceLowerEndpoint, finitePriceUpperEndpoint, hA, hB, hξ]
      using h
  · have hξneg : ξ < -δ := lt_of_not_ge hξ
    obtain ⟨hAc, hBc⟩ := hShort hξneg
    have hP : ∀ k < A.card - 1,
        finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
          finitePrefixBest u B (k + 1) - finitePrefixBest u B k := by
      intro k hk
      exact hPos k (by rw [hAc] at hk; omega)
    have hN : ∀ k < A.card - 1,
        finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
          finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k := by
      intro k hk
      exact hNeg k (by rw [hAc] at hk; omega)
    have hCross := sum_sub_sup_le_sum_sub_inf_of_signed_interlace
      u A B hA hB (by rw [hAc, hBc]) hP hN
    have hMax := le_max_right 0 (A.sup' hA u)
    simp [priceLowerEndpoint, finitePriceUpperEndpoint,
      hA, hB, hAc, hBc, hξ]
    linarith

/-- Pairwise overlap supplies one spending potential shared by all
witnesses for a fixed agent. -/
theorem exists_common_finite_price_interval
    {α : Type*} [DecidableEq α]
    (r : ℕ) (δ ξ : ℝ) (u : α → ℝ)
    (W : Finset (Finset α)) (hW : W.Nonempty)
    (hNonempty : ∀ X ∈ W, X.Nonempty)
    (hSize : ∀ X ∈ W, X.card = r ∨ X.card = r + 1)
    (hShort : ξ < -δ → ∀ X ∈ W, X.card = r)
    (hPos : ∀ A ∈ W, ∀ B ∈ W, ∀ k < r,
      finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
        finitePrefixBest u B (k + 1) - finitePrefixBest u B k)
    (hNeg : ∀ A ∈ W, ∀ B ∈ W, ∀ k < r,
      finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
        finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k) :
    ∃ β : ℝ, ∀ X ∈ W,
      priceLowerEndpoint r u X ≤ β ∧
        β ≤ finitePriceUpperEndpoint r δ ξ u X := by
  let β := W.sup' hW (priceLowerEndpoint r u)
  refine ⟨β, ?_⟩
  intro X hX
  constructor
  · exact Finset.le_sup' (priceLowerEndpoint r u) hX
  · apply Finset.sup'_le
    intro Y hY
    exact finitePriceLower_le_upper_of_signed_interlace
      r δ ξ u Y X (hNonempty Y hY) (hNonempty X hX)
      (hSize Y hY) (hSize X hX)
      (fun hξ => ⟨hShort hξ Y hY, hShort hξ X hX⟩)
      (hPos Y hY X hX) (hNeg Y hY X hX)

end FairDivision.FE
