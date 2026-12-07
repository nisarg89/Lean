import FairDivision.Computation.Optimization.Convexity.OptionPadEndpoints

/-!
# Uniform comparison bundles

A balanced short bundle receives one private zero marker. A long bundle is
merely embedded into `Option`. This puts the two possible bundle sizes on
the same finite ground type and preserves every signed prefix maximum.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Give a short bundle one private zero marker; embed a long bundle unchanged. -/
def normalizedPriceBundle {α : Type*} [DecidableEq α]
    (r : ℕ) (X : Finset α) : Finset (Option α) :=
  if X.card = r then optionPad X else X.image some

theorem normalizedPriceBundle_card {α : Type*} [DecidableEq α]
    (r : ℕ) (X : Finset α)
    (hsize : X.card = r ∨ X.card = r + 1) :
    (normalizedPriceBundle r X).card = r + 1 := by
  by_cases hshort : X.card = r
  · simp [normalizedPriceBundle, hshort, optionPad_card]
  · have hlong : X.card = r + 1 := hsize.resolve_left hshort
    have hinj : Set.InjOn (some : α → Option α) X := by
      intro a _ b _ h
      exact Option.some.inj h
    simp [normalizedPriceBundle, hshort,
      Finset.card_image_iff.mpr hinj, hlong]

theorem normalizedPriceBundle_prefix {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (optionPadPrice u) (normalizedPriceBundle r X) k =
      finitePrefixBest u X k := by
  by_cases hshort : X.card = r
  · simp [normalizedPriceBundle, hshort, optionPad_prefix]
  · have hinj : Set.InjOn (some : α → Option α) X := by
      intro a _ b _ h
      exact Option.some.inj h
    have h := finitePrefixBest_image_of_injOn
      (some : α → Option α) (optionPadPrice u) X hinj k
    simpa [normalizedPriceBundle, hshort, optionPadPrice,
      Function.comp_def] using h.symm

theorem normalizedPriceBundle_neg_prefix {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) (k : ℕ) :
    finitePrefixBest (fun x => -optionPadPrice u x)
      (normalizedPriceBundle r X) k =
      finitePrefixBest (fun x => -u x) X k := by
  by_cases hshort : X.card = r
  · simp [normalizedPriceBundle, hshort, optionPad_neg_prefix]
  · have hinj : Set.InjOn (some : α → Option α) X := by
      intro a _ b _ h
      exact Option.some.inj h
    have h := finitePrefixBest_image_of_injOn
      (some : α → Option α) (fun x => -optionPadPrice u x) X hinj k
    simpa [normalizedPriceBundle, hshort, optionPadPrice,
      Function.comp_def] using h.symm

end FairDivision.Optimization
