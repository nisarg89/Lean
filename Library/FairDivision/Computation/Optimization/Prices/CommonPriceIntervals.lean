import FairDivision.Computation.Optimization.Convexity.NormalizedSignedEndpoint
import Mathlib.Tactic.Linarith

/-!
# Common signed-price deletion intervals

For each fixed agent, score-maximizing witness bundles have interlacing
positive and negative price profiles. Complementary slackness forces short
bundles when the row potential is negative. The resulting deletion
intervals overlap, so a single representative price exists for all witnesses.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Lower endpoint: delete the largest price from a long bundle and the
largest positive price, if any, from a short bundle. -/
noncomputable def priceLowerEndpoint {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) : ℝ :=
  if hX : X.Nonempty then
    (∑ x ∈ X, u x) -
      (if X.card = r then max 0 (X.sup' hX u) else X.sup' hX u)
  else 0

/-- Upper endpoint: delete the least price from a long bundle, or from a
short bundle with negative row potential. Otherwise delete only a
negative-price item, if one exists. -/
noncomputable def priceUpperEndpoint {α : Type*} [DecidableEq α]
    (r : ℕ) (ξ : ℝ) (u : α → ℝ) (X : Finset α) : ℝ :=
  if hX : X.Nonempty then
    (∑ x ∈ X, u x) -
      (if X.card = r ∧ 0 ≤ ξ then min 0 (X.inf' hX u)
        else X.inf' hX u)
  else 0

theorem priceLower_le_priceUpper_of_signed_interlace
    {α : Type*} [DecidableEq α]
    (r : ℕ) (ξ : ℝ) (u : α → ℝ) (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsize : A.card = r ∨ A.card = r + 1)
    (hBsize : B.card = r ∨ B.card = r + 1)
    (hneg : ξ < 0 → A.card = r ∧ B.card = r)
    (hPos : ∀ k < r,
      finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
        finitePrefixBest u B (k + 1) - finitePrefixBest u B k)
    (hNeg : ∀ k < r,
      finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
        finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k) :
    priceLowerEndpoint r u A ≤ priceUpperEndpoint r ξ u B := by
  by_cases hξ : 0 ≤ ξ
  · have h := signed_interlace_normalized_endpoint
      r u A B hA hB hAsize hBsize hPos hNeg
    simpa [priceLowerEndpoint, priceUpperEndpoint, hA, hB, hξ] using h
  · have hξneg : ξ < 0 := lt_of_not_ge hξ
    obtain ⟨hAc, hBc⟩ := hneg hξneg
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
    simp [priceLowerEndpoint, priceUpperEndpoint, hA, hB, hAc, hBc, hξ] 
    linarith

/-- Finite pairwise overlap supplies one representative price for all
witness bundles. -/
theorem exists_common_price_interval
    {α : Type*} [DecidableEq α]
    (r : ℕ) (ξ : ℝ) (u : α → ℝ)
    (W : Finset (Finset α)) (hW : W.Nonempty)
    (hNonempty : ∀ X ∈ W, X.Nonempty)
    (hSize : ∀ X ∈ W, X.card = r ∨ X.card = r + 1)
    (hNegShort : ξ < 0 → ∀ X ∈ W, X.card = r)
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
        β ≤ priceUpperEndpoint r ξ u X := by
  let β := W.sup' hW (priceLowerEndpoint r u)
  refine ⟨β, ?_⟩
  intro X hX
  constructor
  · exact Finset.le_sup' (priceLowerEndpoint r u) hX
  · apply Finset.sup'_le
    intro Y hY
    exact priceLower_le_priceUpper_of_signed_interlace
      r ξ u Y X (hNonempty Y hY) (hNonempty X hX)
      (hSize Y hY) (hSize X hX)
      (fun hξ => ⟨hNegShort hξ Y hY, hNegShort hξ X hX⟩)
      (hPos Y hY X hX) (hNeg Y hY X hX)

end FairDivision.Optimization
