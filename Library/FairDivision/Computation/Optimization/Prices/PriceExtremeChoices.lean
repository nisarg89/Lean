import FairDivision.Computation.Optimization.Prices.CommonPriceIntervals

/-!
# Removals realizing signed-price interval endpoints

For a short bundle, `none` is the private zero comparison item. The
selected item or zero has exactly the extremal price subtracted in the
corresponding endpoint.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_lower_price_removal
    {α : Type*} [DecidableEq α]
    (r : ℕ) (u : α → ℝ) (X : Finset α) (hX : X.Nonempty) :
    ∃ o : Option α,
      (∀ g, o = some g → g ∈ X) ∧
      (o = none → X.card = r) ∧
      optionPadPrice u o =
        (if X.card = r then max 0 (X.sup' hX u) else X.sup' hX u) := by
  obtain ⟨g, hg, hgeq⟩ := Finset.exists_mem_eq_sup' hX u
  by_cases hshort : X.card = r
  · by_cases hpos : 0 ≤ X.sup' hX u
    · refine ⟨some g, ?_, ?_, ?_⟩
      · intro a ha
        have : g = a := Option.some.inj ha
        simpa [← this] using hg
      · intro h
        cases h
      · have hposg : 0 ≤ u g := by simpa [hgeq] using hpos
        simp [optionPadPrice, hshort, hgeq, hposg]
    · refine ⟨none, ?_, ?_, ?_⟩
      · intro a ha
        cases ha
      · intro _
        exact hshort
      · have hneg : X.sup' hX u ≤ 0 := le_of_lt (lt_of_not_ge hpos)
        simp [optionPadPrice, hshort, max_eq_left hneg]
  · refine ⟨some g, ?_, ?_, ?_⟩
    · intro a ha
      have : g = a := Option.some.inj ha
      simpa [← this] using hg
    · intro h
      cases h
    · simp [optionPadPrice, hshort, hgeq]

theorem exists_upper_price_removal
    {α : Type*} [DecidableEq α]
    (r : ℕ) (ξ : ℝ) (u : α → ℝ) (X : Finset α)
    (hX : X.Nonempty) :
    ∃ o : Option α,
      (∀ g, o = some g → g ∈ X) ∧
      (o = none → X.card = r ∧ 0 ≤ ξ) ∧
      optionPadPrice u o =
        (if X.card = r ∧ 0 ≤ ξ then min 0 (X.inf' hX u)
          else X.inf' hX u) := by
  obtain ⟨g, hg, hgeq⟩ := Finset.exists_mem_eq_inf' hX u
  by_cases hclip : X.card = r ∧ 0 ≤ ξ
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

end FairDivision.Optimization
