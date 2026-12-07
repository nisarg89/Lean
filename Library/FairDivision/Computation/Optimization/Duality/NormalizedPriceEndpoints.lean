import FairDivision.Computation.Optimization.Duality.NormalizedPriceBundle

/-!
# Extremal deletions after short-bundle normalization

The private zero marker implements optional removal in a short bundle.
For long bundles, the extrema are the ordinary item-price extrema.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem normalizedPriceBundle_sum {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) :
    (∑ x ∈ normalizedPriceBundle r X, optionPadPrice u x) =
      ∑ x ∈ X, u x := by
  by_cases hshort : X.card = r
  · simpa [normalizedPriceBundle, hshort] using optionPad_sum u X
  · have hinj : Set.InjOn (some : α → Option α) X := by
      intro a _ b _ h
      exact Option.some.inj h
    simp [normalizedPriceBundle, hshort, optionPadPrice,
      Finset.sum_image hinj]

theorem normalizedPriceBundle_sup {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) (hX : X.Nonempty)
    (hnorm : (normalizedPriceBundle r X).Nonempty) :
    (normalizedPriceBundle r X).sup' hnorm (optionPadPrice u) =
      if X.card = r then max 0 (X.sup' hX u) else X.sup' hX u := by
  by_cases hshort : X.card = r
  · simp only [if_pos hshort]
    simpa only [normalizedPriceBundle, if_pos hshort] using optionPad_sup u X hX
  · simp only [if_neg hshort]
    simp only [normalizedPriceBundle, if_neg hshort] at hnorm ⊢
    change (X.image some).sup' _ (optionPadPrice u) = _
    rw [Finset.sup'_image]
    rfl

theorem normalizedPriceBundle_inf {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) (hX : X.Nonempty)
    (hnorm : (normalizedPriceBundle r X).Nonempty) :
    (normalizedPriceBundle r X).inf' hnorm (optionPadPrice u) =
      if X.card = r then min 0 (X.inf' hX u) else X.inf' hX u := by
  by_cases hshort : X.card = r
  · simp only [if_pos hshort]
    simpa only [normalizedPriceBundle, if_pos hshort] using optionPad_inf u X hX
  · simp only [if_neg hshort]
    simp only [normalizedPriceBundle, if_neg hshort] at hnorm ⊢
    change (X.image some).inf' _ (optionPadPrice u) = _
    rw [Finset.inf'_image]
    rfl

end FairDivision.Optimization
