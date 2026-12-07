import FairDivision.Computation.Optimization.Convexity.SignedInterlaceEndpoint

/-!
# Common price interval under exact balance

All witness bundles have the same nonzero cardinality, and every
comparison removes one actual item. Signed prefix interlacing makes
the deletion intervals pairwise intersect.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

noncomputable def exactPriceLower {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) : ℝ :=
  if hX : X.Nonempty then (∑ x ∈ X, u x) - X.sup' hX u else 0

noncomputable def exactPriceUpper {α : Type*} [DecidableEq α]
    (u : α → ℝ) (X : Finset α) : ℝ :=
  if hX : X.Nonempty then (∑ x ∈ X, u x) - X.inf' hX u else 0

theorem exists_common_exact_price_interval
    {α : Type*} [DecidableEq α]
    (K : ℕ) (u : α → ℝ)
    (W : Finset (Finset α)) (hW : W.Nonempty)
    (hNonempty : ∀ X ∈ W, X.Nonempty)
    (hCard : ∀ X ∈ W, X.card = K)
    (hPos : ∀ A ∈ W, ∀ B ∈ W, ∀ k < K - 1,
      finitePrefixBest u A (k + 2) - finitePrefixBest u A (k + 1) ≤
        finitePrefixBest u B (k + 1) - finitePrefixBest u B k)
    (hNeg : ∀ A ∈ W, ∀ B ∈ W, ∀ k < K - 1,
      finitePrefixBest (fun x => -u x) B (k + 2) -
          finitePrefixBest (fun x => -u x) B (k + 1) ≤
        finitePrefixBest (fun x => -u x) A (k + 1) -
          finitePrefixBest (fun x => -u x) A k) :
    ∃ β : ℝ, ∀ X ∈ W,
      exactPriceLower u X ≤ β ∧ β ≤ exactPriceUpper u X := by
  let β := W.sup' hW (exactPriceLower u)
  refine ⟨β, ?_⟩
  intro X hX
  constructor
  · exact Finset.le_sup' (exactPriceLower u) hX
  · apply Finset.sup'_le
    intro Y hY
    have hCross := sum_sub_sup_le_sum_sub_inf_of_signed_interlace
      u Y X (hNonempty Y hY) (hNonempty X hX)
      (by rw [hCard Y hY, hCard X hX])
      (by simpa only [hCard Y hY] using hPos Y hY X hX)
      (by simpa only [hCard Y hY] using hNeg Y hY X hX)
    simpa [exactPriceLower, exactPriceUpper,
      hNonempty Y hY, hNonempty X hX] using hCross

end FairDivision.Optimization
