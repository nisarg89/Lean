import BalancedFairDivision.Addendum.Definitions
import Mathlib.Order.Interval.Set.LinearOrder

/-! Half-open physical components and interval geometry of rounded item bundles. -/

open Set
open scoped Classical

namespace FairDivision.BF.Addendum.CakeRoundingGeometry

/-- Item `g` occupies the half-open unit cell starting at its index. -/
def itemCell {m : ℕ} (g : Fin m) : Set ℝ :=
  Ico (g.val : ℝ) ((g.val : ℝ) + 1)

private theorem itemCell_subset_of_between {m : ℕ} {first middle last : Fin m}
    {left right : ℝ} (hfirst : ((itemCell first) ∩ Ico left right).Nonempty)
    (hlast : ((itemCell last) ∩ Ico left right).Nonempty)
    (hfm : first.val < middle.val) (hml : middle.val < last.val) :
    itemCell middle ⊆ Ico left right := by
  obtain ⟨low, hlc, hli⟩ := hfirst
  obtain ⟨high, hhc, hhi⟩ := hlast
  have hfm' : (first.val : ℝ) + 1 ≤ (middle.val : ℝ) := by exact_mod_cast hfm
  have hml' : (middle.val : ℝ) + 1 ≤ (last.val : ℝ) := by exact_mod_cast hml
  exact Ico_subset_Ico (hli.1.trans (hlc.2.le.trans hfm'))
    (hml'.trans (hhc.1.trans hhi.2.le))

/-- The selected items touching a component form an item interval, even if the
component is only part of the cake used to force selection of whole cells. -/
theorem touchingSelection_eq_itemInterval {m : ℕ} (selected : Finset (Fin m))
    {cake : Set ℝ} {left right : ℝ} (hcomponent : Ico left right ⊆ cake)
    (hcore : ∀ g, itemCell g ⊆ cake → g ∈ selected) :
    ∃ start stop, selected.filter (fun g => ((itemCell g) ∩ Ico left right).Nonempty) =
      itemInterval m start stop := by
  classical
  let touches := fun g : Fin m => ((itemCell g) ∩ Ico left right).Nonempty
  let kept := selected.filter touches
  change ∃ start stop, kept = itemInterval m start stop
  by_cases hne : kept.Nonempty
  · let first := kept.min' hne
    let last := kept.max' hne
    have hfirst := kept.min'_mem hne
    have hlast := kept.max'_mem hne
    refine ⟨first.val, last.val + 1, ?_⟩
    ext g
    simp only [itemInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hg
      have hlo : first ≤ g := kept.min'_le g hg
      have hhi : g ≤ last := kept.le_max' g hg
      exact ⟨hlo, Nat.lt_succ_of_le hhi⟩
    · rintro ⟨hlo, hhi⟩
      by_cases heq : g = first
      · exact heq.symm ▸ hfirst
      by_cases heq' : g = last
      · exact heq'.symm ▸ hlast
      have hfm : first.val < g.val := lt_of_le_of_ne hlo (fun eq => heq (Fin.ext eq.symm))
      have hml : g.val < last.val := lt_of_le_of_ne (Nat.le_of_lt_succ hhi)
        (fun eq => heq' (Fin.ext eq))
      have hcell : itemCell g ⊆ Ico left right := itemCell_subset_of_between
        (Finset.mem_filter.mp hfirst).2 (Finset.mem_filter.mp hlast).2 hfm hml
      exact Finset.mem_filter.mpr ⟨hcore g (hcell.trans hcomponent),
        ⟨(g.val : ℝ), ⟨le_rfl, by linarith⟩, hcell ⟨le_rfl, by linarith⟩⟩⟩
  · refine ⟨0, 0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    ext g
    simp [itemInterval]

/-- Rounding a single half-open component gives one item interval. No whole
item is required, and the empty selection is allowed. -/
theorem selection_eq_itemInterval {m : ℕ} (selected : Finset (Fin m)) {left right : ℝ}
    (hcore : ∀ g, itemCell g ⊆ Ico left right → g ∈ selected)
    (hsupport : ∀ g ∈ selected, ((itemCell g) ∩ Ico left right).Nonempty) :
    ∃ start stop, selected = itemInterval m start stop := by
  classical
  obtain ⟨start, stop, heq⟩ := touchingSelection_eq_itemInterval selected Subset.rfl hcore
  refine ⟨start, stop, ?_⟩
  rw [← heq, Finset.filter_true_of_mem hsupport]

/-- For two physical components, whole-cell containment is tested against their
union. The resulting item intervals need not be disjoint: a selected item
touching both components belongs to both intervals. -/
theorem selection_eq_union_itemIntervals {itemCount : ℕ} (selected : Finset (Fin itemCount))
    {left₁ right₁ left₂ right₂ : ℝ}
    (hcore : ∀ item, itemCell item ⊆ Ico left₁ right₁ ∪ Ico left₂ right₂ → item ∈ selected)
    (hsupport : ∀ item ∈ selected,
      (itemCell item ∩ (Ico left₁ right₁ ∪ Ico left₂ right₂)).Nonempty) :
    ∃ start₁ stop₁ start₂ stop₂,
      selected = itemInterval itemCount start₁ stop₁ ∪ itemInterval itemCount start₂ stop₂ := by
  obtain ⟨start₁, stop₁, hfirst⟩ := touchingSelection_eq_itemInterval selected
    (left := left₁) (right := right₁) subset_union_left hcore
  obtain ⟨start₂, stop₂, hsecond⟩ := touchingSelection_eq_itemInterval selected
    (left := left₂) (right := right₂) subset_union_right hcore
  have hsplit : selected =
      (selected.filter fun item => (itemCell item ∩ Ico left₁ right₁).Nonempty) ∪
      (selected.filter fun item => (itemCell item ∩ Ico left₂ right₂).Nonempty) := by
    ext item
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hitem
      obtain ⟨point, hcell, hcomponent⟩ := hsupport item hitem
      rcases hcomponent with hhit | hhit
      · exact Or.inl ⟨hitem, point, hcell, hhit⟩
      · exact Or.inr ⟨hitem, point, hcell, hhit⟩
    · rintro (⟨hitem, _⟩ | ⟨hitem, _⟩) <;> exact hitem
  exact ⟨start₁, stop₁, start₂, stop₂, by simpa only [hfirst, hsecond] using hsplit⟩

/-- The two-component result in the addendum's bundle predicate. -/
theorem selection_hasAtMostTwoIntervals {itemCount : ℕ} (selected : Finset (Fin itemCount))
    {left₁ right₁ left₂ right₂ : ℝ}
    (hcore : ∀ item, itemCell item ⊆ Ico left₁ right₁ ∪ Ico left₂ right₂ → item ∈ selected)
    (hsupport : ∀ item ∈ selected,
      (itemCell item ∩ (Ico left₁ right₁ ∪ Ico left₂ right₂)).Nonempty) :
    HasAtMostIntervals 2 selected := by
  obtain ⟨start₁, stop₁, start₂, stop₂, hsplit⟩ :=
    selection_eq_union_itemIntervals selected hcore hsupport
  refine ⟨{(start₁, stop₁), (start₂, stop₂)}, ?_, ?_⟩
  · simpa only [Finset.card_singleton] using
      (Finset.card_insert_le (start₁, stop₁) ({(start₂, stop₂)} : Finset (ℕ × ℕ)))
  · simpa only [Finset.biUnion_insert, Finset.singleton_biUnion] using hsplit

/-- Touching or overlapping physical components merge before rounding. In
particular, a unit cell that straddles their join can be whole in the union. -/
theorem selection_eq_itemInterval_of_touching {itemCount : ℕ} (selected : Finset (Fin itemCount))
    {left₁ right₁ left₂ right₂ : ℝ} (hforward : left₂ ≤ right₁) (hbackward : left₁ ≤ right₂)
    (hcore : ∀ item, itemCell item ⊆ Ico left₁ right₁ ∪ Ico left₂ right₂ → item ∈ selected)
    (hsupport : ∀ item ∈ selected,
      (itemCell item ∩ (Ico left₁ right₁ ∪ Ico left₂ right₂)).Nonempty) :
    ∃ start stop, selected = itemInterval itemCount start stop := by
  rw [Ico_union_Ico' hforward hbackward] at hcore hsupport
  exact selection_eq_itemInterval selected hcore hsupport

end FairDivision.BF.Addendum.CakeRoundingGeometry
