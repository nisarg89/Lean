import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

namespace FairDivision.Addendum.CakeFavoriteConnectivity

open Finset
open scoped BigOperators

abbrev Placement (Row Col : Type*) := Row → Finset Col

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row] [DecidableEq Col]

def IsFace (capacity : Row → ℕ) (face : Placement Row Col) : Prop :=
  (∀ row, (face row).card ≤ capacity row) ∧ Pairwise (fun left right => Disjoint (face left) (face right))

def IsSaturated (capacity : Row → ℕ) (face : Placement Row Col) : Prop :=
  (∀ row, (face row).card = capacity row) ∧ Pairwise (fun left right => Disjoint (face left) (face right))

def Vacant (face : Placement Row Col) (column : Col) : Prop :=
  ∀ row, column ∉ face row

omit [DecidableEq Row] in
private theorem exists_vacant [Fintype Col] (face : Placement Row Col)
    (hcard : (∑ row, (face row).card) < Fintype.card Col) :
    ∃ column, Vacant face column := by
  classical
  let occupied := (univ : Finset Row).biUnion face
  have hoccupied : occupied.card < (univ : Finset Col).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_biUnion_le) hcard
  obtain ⟨column, _, hfree⟩ := exists_mem_notMem_of_card_lt_card hoccupied
  exact ⟨column, fun row hmem => hfree (mem_biUnion.mpr ⟨row, mem_univ _, hmem⟩)⟩

theorem exists_saturated_extension [Fintype Col] (capacity : Row → ℕ)
    (hwidth : (∑ row, capacity row) ≤ Fintype.card Col) (face : Placement Row Col)
    (hface : IsFace capacity face) :
    ∃ facet, IsSaturated capacity facet ∧ ∀ row, face row ⊆ facet row := by
  classical
  suffices ∀ deficit (current : Placement Row Col), IsFace capacity current →
      (∑ row, capacity row) - (∑ row, (current row).card) = deficit →
      ∃ facet, IsSaturated capacity facet ∧ ∀ row, current row ⊆ facet row by
    exact this _ face hface rfl
  intro deficit
  induction deficit using Nat.strong_induction_on with
  | h deficit ih =>
    intro current hcurrent hdeficit
    by_cases hfull : ∀ row, (current row).card = capacity row
    · exact ⟨current, ⟨hfull, hcurrent.2⟩, fun _ => Subset.rfl⟩
    obtain ⟨row, hrow⟩ := not_forall.mp hfull
    have hlt : (current row).card < capacity row := lt_of_le_of_ne (hcurrent.1 row) hrow
    have hsum : (∑ r, (current r).card) < ∑ r, capacity r :=
      sum_lt_sum (fun r _ => hcurrent.1 r) ⟨row, mem_univ _, hlt⟩
    obtain ⟨column, hfree⟩ := exists_vacant current (lt_of_lt_of_le hsum hwidth)
    let next := Function.update current row (insert column (current row))
    have hsub (r : Row) : current r ⊆ next r := by
      by_cases hr : r = row
      · subst r
        simp [next]
      · simp [next, hr]
    have hcount : ∀ r, (next r).card = (current r).card + if r = row then 1 else 0 := by
      intro r
      by_cases hr : r = row
      · subst r
        simp [next, card_insert_of_notMem (hfree row)]
      · simp [next, hr]
    have hnext : IsFace capacity next := by
      refine ⟨?_, ?_⟩
      · intro r
        rw [hcount]
        split_ifs with hr
        · subst r
          exact Nat.succ_le_of_lt hlt
        · exact Nat.add_zero _ ▸ hcurrent.1 r
      · intro left right hne
        by_cases hl : left = row
        · subst left
          simpa [next, Function.update_of_ne hne.symm, disjoint_insert_left, hfree right]
            using hcurrent.2 hne
        · by_cases hr : right = row
          · subst right
            simpa [next, Function.update_of_ne hl, disjoint_insert_right, hfree left]
              using hcurrent.2 hne
          · simpa [next, Function.update_of_ne hl, Function.update_of_ne hr] using hcurrent.2 hne
    have hsingle : (∑ r : Row, if r = row then 1 else 0 : ℕ) = 1 := by
      rw [sum_eq_single row]
      · simp
      · intro r _ hr
        simp [hr]
      · simp
    have hsumNext : (∑ r, (next r).card) = (∑ r, (current r).card) + 1 := by
      simp only [hcount, sum_add_distrib, hsingle]
    obtain ⟨facet, hfacet, hcontains⟩ :=
      ih ((∑ r, capacity r) - (∑ r, (next r).card)) (by omega) next hnext rfl
    exact ⟨facet, hfacet, fun r => (hsub r).trans (hcontains r)⟩

omit [Fintype Row] in
def moveRook (facet : Placement Row Col) (row : Row) (old new : Col) : Placement Row Col :=
  Function.update facet row (insert new ((facet row).erase old))

omit [Fintype Row] in
theorem moveRook_saturated {capacity : Row → ℕ} {facet : Placement Row Col}
    {row : Row} {old new : Col} (hfacet : IsSaturated capacity facet)
    (hold : old ∈ facet row) (hfree : Vacant facet new) :
    IsSaturated capacity (moveRook facet row old new) := by
  have hkeep (other : Row) (hne : other ≠ row) : moveRook facet row old new other = facet other :=
    Function.update_of_ne hne _ _
  have hmove : moveRook facet row old new row = insert new ((facet row).erase old) :=
    Function.update_self _ _ _
  have hdisj (other : Row) (hne : row ≠ other) :
      Disjoint (moveRook facet row old new row) (moveRook facet row old new other) := by
    rw [hmove, hkeep other hne.symm, disjoint_insert_left]
    exact ⟨hfree other, (hfacet.2 hne).mono_left (erase_subset _ _)⟩
  refine ⟨?_, ?_⟩
  · intro other
    by_cases heq : other = row
    · subst other
      rw [hmove, card_insert_of_notMem (fun hmem => hfree row (mem_of_mem_erase hmem)),
        card_erase_add_one hold]
      exact hfacet.1 row
    · rw [hkeep other heq]
      exact hfacet.1 other
  · intro left right hne
    by_cases hl : left = row
    · subst left
      exact hdisj right hne
    · by_cases hr : right = row
      · subst right
        exact (hdisj left hne.symm).symm
      · rw [hkeep left hl, hkeep right hr]
        exact hfacet.2 hne

omit [Fintype Row] in
theorem moveRook_intersection {facet : Placement Row Col} {row : Row} {old new : Col}
    (hfree : Vacant facet new) (other : Row) :
    moveRook facet row old new other ∩ facet other =
      if other = row then (facet other).erase old else facet other := by
  by_cases heq : other = row
  · subst other
    ext column
    by_cases hnew : column = new
    · subst column
      simp [hfree row]
    · simp [moveRook, hnew]
  · simp [moveRook, heq]

def ScanVacancyEarlier (before : Col → Col → Prop) (left right : Placement Row Col) : Prop :=
  ∃ pivot, (∀ column, before column pivot →
      (∃ row, column ∈ right row) ∧ ∀ row, column ∈ left row ↔ column ∈ right row) ∧
    Vacant left pivot ∧ ∃ row, pivot ∈ right row

omit [Fintype Row] in
theorem exchange_at_scan_pivot {capacity : Row → ℕ} {left right : Placement Row Col}
    {before : Col → Col → Prop} {row : Row} {pivot free : Col}
    (hright : IsSaturated capacity right) (hpivot : pivot ∈ right row)
    (hnotLeft : pivot ∉ left row) (hfree : Vacant right free)
    (hstrict : ¬ before pivot pivot)
    (hprefix : ∀ column, before column pivot → ∃ r, column ∈ right r) :
    ∃ earlier, IsSaturated capacity earlier ∧ ScanVacancyEarlier before earlier right ∧
      ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
        earlier r ∩ right r = if r = row then (right r).erase pivot else right r := by
  let earlier := moveRook right row pivot free
  have hne : pivot ≠ free := fun heq => hfree row (heq ▸ hpivot)
  have hbefore (column : Col) (hcol : before column pivot) :
      ∀ r, column ∈ earlier r ↔ column ∈ right r := by
    obtain ⟨r, hr⟩ := hprefix column hcol
    have hnotFree : column ≠ free := fun heq => hfree r (heq ▸ hr)
    have hnotPivot : column ≠ pivot := fun heq => hstrict (heq ▸ hcol)
    intro r'
    by_cases heq : r' = row
    · subst r'
      simp [earlier, moveRook, hnotFree, hnotPivot]
    · simp [earlier, moveRook, heq]
  refine ⟨earlier, moveRook_saturated hright hpivot hfree, ?_, ?_⟩
  · refine ⟨pivot, fun column hcol => ⟨hprefix column hcol, hbefore column hcol⟩, ?_, row, hpivot⟩
    intro r
    by_cases hr : r = row
    · subst r
      simp [earlier, moveRook, hne]
    · have hnot : pivot ∉ right r := fun hmem => disjoint_left.mp (hright.2 hr) hmem hpivot
      simpa [earlier, moveRook, hr] using hnot
  · intro r
    have hinter := moveRook_intersection (row := row) (old := pivot) hfree r
    refine ⟨?_, hinter⟩
    change left r ∩ right r ⊆ moveRook right row pivot free r ∩ right r
    rw [hinter]
    intro column hmem
    obtain ⟨hleft, hrightMem⟩ := mem_inter.mp hmem
    split_ifs with hr
    · subst r
      exact mem_erase.mpr ⟨fun heq => hnotLeft (heq ▸ hleft), hrightMem⟩
    · exact hrightMem

section OrderedColumns

variable [LinearOrder Col]

def FirstRowEarlier (first : Row) (left right : Placement Row Col) : Prop :=
  ∃ pivot, pivot ∉ left first ∧ pivot ∈ right first ∧
    ∀ column, pivot < column → (column ∈ left first ↔ column ∈ right first)

def LacunaBefore (top : Finset Col) (left right : Col) : Prop :=
  left ∉ top ∧ right ∉ top ∧
    ((∃ separator ∈ top, left < separator ∧ separator < right) ∨
      (right < left ∧ ¬ ∃ separator ∈ top, right < separator ∧ separator < left))

omit [DecidableEq Col] in
private theorem lacunaBefore_asymm {top : Finset Col} {left right : Col}
    (hforward : LacunaBefore top left right) : ¬ LacunaBefore top right left := by
  intro hbackward
  rcases hforward.2.2 with hsep | ⟨hlt, hno⟩ <;>
    rcases hbackward.2.2 with hsep' | ⟨hlt', hno'⟩
  · obtain ⟨_, _, hleft, hright⟩ := hsep
    obtain ⟨_, _, hright', hleft'⟩ := hsep'
    exact lt_asymm (lt_trans hleft hright) (lt_trans hright' hleft')
  · exact hno' hsep
  · exact hno hsep'
  · exact lt_asymm hlt hlt'

omit [Fintype Row] [DecidableEq Row] [LinearOrder Col] in
private theorem row_eq_of_intersection {capacity : Row → ℕ} {left right : Placement Row Col}
    (hleft : IsSaturated capacity left) (hright : IsSaturated capacity right) (row : Row)
    (hinter : left row ∩ right row = right row) : left row = right row := by
  have hsub : right row ⊆ left row := by
    intro column hmem
    exact (mem_inter.mp (hinter.symm ▸ hmem)).1
  exact (eq_of_subset_of_card_le hsub (by rw [hleft.1 row, hright.1 row])).symm

theorem exchange_at_lacuna_disagreement [Fintype Col] {capacity : Row → ℕ}
    {left right : Placement Row Col} {first row : Row} {pivot : Col}
    (hrows : 2 ≤ Fintype.card Row)
    (hwidth : (∑ r, capacity r) + Fintype.card Row - 1 ≤ Fintype.card Col)
    (hleft : IsSaturated capacity left) (hright : IsSaturated capacity right)
    (hpivot : pivot ∈ right row) (hpivotOff : pivot ∉ right first)
    (hdecision : Vacant left pivot ∨ ∃ other, other ≠ row ∧ pivot ∈ left other)
    (hprefix : ∀ column, LacunaBefore (right first) column pivot → ∃ r, column ∈ right r) :
    ∃ earlier, IsSaturated capacity earlier ∧ earlier first = right first ∧
      ScanVacancyEarlier (LacunaBefore (right first)) earlier right ∧
      ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
        earlier r ∩ right r = if r = row then (right r).erase pivot else right r := by
  have htotal : (∑ r, (right r).card) < Fintype.card Col := by
    simp only [hright.1]
    omega
  obtain ⟨free, hfree⟩ := exists_vacant right htotal
  have hnotLeft : pivot ∉ left row := by
    rcases hdecision with hvac | ⟨other, hne, hother⟩
    · exact hvac row
    · exact fun hmem => disjoint_left.mp (hleft.2 hne) hother hmem
  obtain ⟨earlier, hear, hscan, hinter⟩ := exchange_at_scan_pivot hright hpivot hnotLeft hfree
    (fun h => lacunaBefore_asymm h h) hprefix
  have hrowNe : first ≠ row := fun heq => hpivotOff (heq.symm ▸ hpivot)
  have hfirst : earlier first ∩ right first = right first := by
    simpa only [ite_eq_right hrowNe] using (hinter first).2
  exact ⟨earlier, hear, row_eq_of_intersection hear hright first hfirst, hscan, hinter⟩

theorem exchange_at_first_row [Fintype Col] {capacity : Row → ℕ}
    {left right : Placement Row Col} {first : Row}
    (hwidth : (∑ r, capacity r) + Fintype.card Row - 1 ≤ Fintype.card Col)
    (hleft : IsSaturated capacity left) (hright : IsSaturated capacity right)
    (horder : FirstRowEarlier first left right) :
    ∃ earlier row pivot, pivot ∈ right row ∧ pivot ∉ left row ∧
      IsSaturated capacity earlier ∧
      (FirstRowEarlier first earlier right ∨
        (earlier first = right first ∧ ScanVacancyEarlier (LacunaBefore (right first)) earlier right)) ∧
      ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
        earlier r ∩ right r = if r = row then (right r).erase pivot else right r := by
  classical
  obtain ⟨pivot, hpivotLeft, hpivot, hagree⟩ := horder
  by_cases hlow : ∃ free, Vacant right free ∧ free < pivot
  · obtain ⟨free, hfree, hlt⟩ := hlow
    let earlier := moveRook right first pivot free
    refine ⟨earlier, first, pivot, hpivot, hpivotLeft, moveRook_saturated hright hpivot hfree,
      Or.inl ⟨pivot, ?_, hpivot, ?_⟩, ?_⟩
    · simp [earlier, moveRook, ne_of_gt hlt]
    · intro column hcol
      simp [earlier, moveRook, ne_of_gt hcol, ne_of_gt (lt_trans hlt hcol)]
    · intro r
      have hinter := moveRook_intersection (row := first) (old := pivot) hfree r
      refine ⟨?_, hinter⟩
      change left r ∩ right r ⊆ moveRook right first pivot free r ∩ right r
      rw [hinter]
      intro column hmem
      obtain ⟨hle, hri⟩ := mem_inter.mp hmem
      split_ifs with hr
      · subst r
        exact mem_erase.mpr ⟨fun heq => hpivotLeft (heq ▸ hle), hri⟩
      · exact hri
  · have hnotSubset : ¬ left first ⊆ right first := by
      intro hsub
      have heq := eq_of_subset_of_card_le hsub (by rw [hleft.1 first, hright.1 first])
      exact hpivotLeft (heq.symm ▸ hpivot)
    obtain ⟨missing, hmissingLeft, hmissingRight⟩ :
        ∃ missing, missing ∈ left first ∧ missing ∉ right first := by
      by_contra hnone
      exact hnotSubset (fun column hmem => by
        by_contra hmiss
        exact hnone ⟨column, hmem, hmiss⟩)
    have hmissingLt : missing < pivot := by
      rcases lt_trichotomy missing pivot with hlt | heq | hgt
      · exact hlt
      · exact (hpivotLeft (heq ▸ hmissingLeft)).elim
      · exact (hmissingRight ((hagree missing hgt).1 hmissingLeft)).elim
    have hoccupied : ∃ row, missing ∈ right row := by
      by_contra hnone
      exact hlow ⟨missing, fun row hmem => hnone ⟨row, hmem⟩, hmissingLt⟩
    obtain ⟨row, hrow⟩ := hoccupied
    have hrowNe : row ≠ first := fun heq => hmissingRight (heq ▸ hrow)
    have hnotLeft : missing ∉ left row := fun hmem =>
      disjoint_left.mp (hleft.2 hrowNe) hmem hmissingLeft
    have hprefix (column : Col) (hcol : LacunaBefore (right first) column missing) :
        ∃ r, column ∈ right r := by
      by_contra hnone
      have hvac : Vacant right column := fun r hmem => hnone ⟨r, hmem⟩
      have hgt : pivot < column := lt_of_le_of_ne
        (le_of_not_gt (fun hlt => hlow ⟨column, hvac, hlt⟩))
        (fun heq => hvac first (heq ▸ hpivot))
      exact lacunaBefore_asymm ⟨hmissingRight, hvac first,
        Or.inl ⟨pivot, hpivot, hmissingLt, hgt⟩⟩ hcol
    have htotal : (∑ r, (right r).card) < Fintype.card Col := by
      have hrows : 2 ≤ Fintype.card Row := calc
        2 = ({row, first} : Finset Row).card := by simp [hrowNe]
        _ ≤ _ := card_le_univ _
      simp only [hright.1]
      omega
    obtain ⟨free, hfree⟩ := exists_vacant right htotal
    obtain ⟨earlier, hear, hscan, hinter⟩ := exchange_at_scan_pivot hright hrow hnotLeft hfree
      (fun h => lacunaBefore_asymm h h) hprefix
    have hfirst := (hinter first).2
    simp only [ite_eq_right hrowNe.symm] at hfirst
    exact ⟨earlier, row, missing, hrow, hnotLeft, hear,
      Or.inr ⟨row_eq_of_intersection hear hright first hfirst, hscan⟩, hinter⟩

end OrderedColumns

theorem residual_width {width total rows width' total' rows' fixed : ℕ}
    (hwidth : total + rows - 1 ≤ width) (hcols : width' + fixed + 1 = width)
    (hcapacity : total' + fixed = total) (hrows : rows' + 1 ≤ rows) :
    total' + rows' - 1 ≤ width' := by omega

omit [Fintype Row] [DecidableEq Row] in
theorem restrict_saturated {capacity : Row → ℕ} {facet : Placement Row Col}
    (hfacet : IsSaturated capacity facet) (retained : Finset Col) :
    IsSaturated (fun r => capacity r - ((facet r).filter fun c => c ∉ retained).card)
      (fun r => (facet r).filter fun c => c ∈ retained) := by
  refine ⟨?_, ?_⟩
  · intro row
    dsimp only
    have hpartition := card_filter_add_card_filter_not (s := facet row) (· ∈ retained)
    rw [hfacet.1 row] at hpartition
    omega
  · intro left right hne
    exact (hfacet.2 hne).mono (filter_subset _ _) (filter_subset _ _)

omit [Fintype Row] [DecidableEq Row] in
theorem restore_saturated {capacity fixedCapacity residualCapacity : Row → ℕ}
    {fixed residual : Placement Row Col} (hfixed : IsSaturated fixedCapacity fixed)
    (hresidual : IsSaturated residualCapacity residual)
    (hdisj : ∀ left right, Disjoint (fixed left) (residual right))
    (hcapacity : ∀ row, fixedCapacity row + residualCapacity row = capacity row) :
    IsSaturated capacity (fun row => fixed row ∪ residual row) := by
  refine ⟨?_, ?_⟩
  · intro row
    dsimp only
    rw [card_union_of_disjoint (hdisj row row), hfixed.1 row, hresidual.1 row, hcapacity row]
  · intro left right hne
    exact (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hfixed.2 hne, hdisj left right⟩,
        disjoint_union_right.mpr ⟨(hdisj right left).symm, hresidual.2 hne⟩⟩)

omit [Fintype Row] in
theorem lift_residual_intersection {fixed left right earlier : Placement Row Col}
    {row : Row} {pivot : Col} (hfixed : pivot ∉ fixed row)
    (hinter : ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
      earlier r ∩ right r = if r = row then (right r).erase pivot else right r) :
    ∀ r, (fixed r ∪ left r) ∩ (fixed r ∪ right r) ⊆
        (fixed r ∪ earlier r) ∩ (fixed r ∪ right r) ∧
      (fixed r ∪ earlier r) ∩ (fixed r ∪ right r) =
        if r = row then (fixed r ∪ right r).erase pivot else fixed r ∪ right r := by
  have hunion (common part whole : Finset Col) :
      (common ∪ part) ∩ (common ∪ whole) = common ∪ (part ∩ whole) := by
    ext column
    by_cases hmem : column ∈ common <;> simp [hmem]
  intro r
  simp only [hunion]
  refine ⟨union_subset_union Subset.rfl (hinter r).1, ?_⟩
  rw [(hinter r).2]
  split_ifs with hr
  · subst r
    ext column
    by_cases hcol : column = pivot
    · subst column
      simp [hfixed]
    · simp [hcol]
  · rfl


end FairDivision.Addendum.CakeFavoriteConnectivity
