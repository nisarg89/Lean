import BalancedFairDivision.Addendum.SmallThreeIncidenceTable
import Batteries.Tactic.OpenPrivate

/-! Four partial items occupy the four internal cuts one at a time. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.SmallThreeCutSaturation

open SmallThreeIncidenceTable

open private cuts_union_card cuts_union_subset internal_card ordered_run_pair item_end_le
  from BalancedFairDivision.Addendum.SmallThreeIncidenceTable

private theorem internal_of_inside {m : ℕ} (cuts : OrderedCuts m 5) (g : Fin m)
    (i : Fin 5) (after : (g.val : ℝ) < cuts.coord i.succ)
    (before : cuts.coord i.succ < (g.val : ℝ) + 1) : i ∈ CutsInItem cuts g := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,before.trans_le (item_end_le g)⟩,after,before⟩

theorem saturated_cut_items {m : ℕ} (cuts : OrderedCuts m 5) (label : Fin 5 → Fin 3)
    (items : Finset (Fin m)) (hcard : items.card = 4)
    (hpartial : ∀ g ∈ items, 2 ≤ (Supports cuts label g).card) :
    ∃ cutItem : Fin 4 → Fin m, StrictMono cutItem ∧
      (∀ i, cutItem i ∈ items) ∧ (∀ g ∈ items, ∃ i, cutItem i = g) ∧
      (∀ i, ((cutItem i).val : ℝ) < cuts.coord i.castSucc.succ ∧
        cuts.coord i.castSucc.succ < ((cutItem i).val : ℝ) + 1) ∧
      (∀ i, Supports cuts label (cutItem i) = {label i.castSucc,label i.succ}) := by
  classical
  have each (g : Fin m) (hg : g ∈ items) : 1 ≤ (CutsInItem cuts g).card := by
    have cover := support_card_le_cut_card cuts label g
    have count := hpartial g hg
    omega
  have budget := cut_budget (by decide) cuts items
  have singles (g : Fin m) (hg : g ∈ items) : (CutsInItem cuts g).card ≤ 1 := by
    by_contra! large
    have more : (∑ _ ∈ items, (1 : ℕ)) < ∑ j ∈ items, (CutsInItem cuts j).card :=
      Finset.sum_lt_sum each ⟨g,hg,large⟩
    simp [hcard] at more
    omega
  have enough : 4 ≤ (items.biUnion (CutsInItem cuts)).card := by
    rw [cuts_union_card]
    simpa [hcard] using (Finset.sum_le_sum (s := items) (f := fun _ => (1 : ℕ)) each)
  have every : items.biUnion (CutsInItem cuts) = InternalCuts cuts :=
    Finset.eq_of_subset_of_card_le (cuts_union_subset cuts items)
      ((internal_card (by decide) cuts).trans (by simpa using enough))
  have witnesses (i : Fin 4) : ∃ g ∈ items,
      (g.val : ℝ) < cuts.coord i.castSucc.succ ∧
        cuts.coord i.castSucc.succ < (g.val : ℝ) + 1 := by
    have leftOfEnd : i.castSucc.succ < Fin.last 5 := by
      have bound := i.isLt
      change i.val+1 < 5
      omega
    have inside : i.castSucc ∈ InternalCuts cuts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cuts.ordered leftOfEnd).trans_eq cuts.finish⟩
    rw [← every] at inside
    obtain ⟨g,hg,prior⟩ := Finset.mem_biUnion.mp inside
    exact ⟨g,hg,(Finset.mem_filter.mp prior).2⟩
  choose selected selected_mem bounds using witnesses
  have increasing : StrictMono selected := by
    intro i j ij
    have rising : cuts.coord i.castSucc.succ < cuts.coord j.castSucc.succ :=
      cuts.ordered (by change i.val+1 < j.val+1; omega)
    rcases lt_trichotomy (selected i) (selected j) with correct | equal | wrong
    · exact correct
    · have p : i.castSucc ∈ CutsInItem cuts (selected i) :=
        internal_of_inside cuts _ _ (bounds i).1 (bounds i).2
      have q : j.castSucc ∈ CutsInItem cuts (selected i) := equal.symm ▸
        internal_of_inside cuts _ _ (bounds j).1 (bounds j).2
      have same := Finset.card_le_one_iff.mp (singles _ (selected_mem i)) p q
      have values : i.castSucc.val = j.castSucc.val := congrArg (fun c : Fin 5 => c.val) same
      exact ((ne_of_lt ij) (Fin.ext values)).elim
    · have sides : ((selected j).val : ℝ) + 1 ≤ (selected i).val := by
        exact_mod_cast Nat.succ_le_of_lt wrong
      linarith [(bounds i).1,(bounds j).2]
  have image : Finset.univ.image selected = items := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact selected_mem i
    · rw [Finset.card_image_of_injective _ increasing.injective, Finset.card_univ, Fintype.card_fin]
      omega
  have surj (g : Fin m) (hg : g ∈ items) : ∃ i, selected i = g := by
    rw [← image] at hg
    obtain ⟨i,_,equal⟩ := Finset.mem_image.mp hg
    exact ⟨i,equal⟩
  refine ⟨selected,increasing,selected_mem,surj,bounds,?_⟩
  intro i
  let g := selected i
  let left := i.castSucc
  let right := i.succ
  have adjacent : left.succ = right.castSucc := Fin.ext rfl
  have positiveLeft : left.castSucc < left.succ := by change i.val < i.val+1; omega
  have positiveRight : right.castSucc < right.succ := by change i.val+1 < i.val+1+1; omega
  have leftEnd := (bounds i).2
  have rightStart := (bounds i).1
  have hitL : Hits cuts g left :=
    ⟨(cuts.ordered positiveLeft).trans leftEnd,rightStart⟩
  have hitR : Hits cuts g right := by
    rw [adjacent] at leftEnd rightStart
    exact ⟨leftEnd,rightStart.trans (cuts.ordered positiveRight)⟩
  have containsLeft : left ∈ CutsInItem cuts g :=
    internal_of_inside cuts g left (bounds i).1 (bounds i).2
  have exclusive (j : Fin 5) (hit : Hits cuts g j) : j = left ∨ j = right := by
    rcases lt_trichotomy j left with early | equal | late
    · have upper := (ordered_run_pair cuts early).trans_lt hitL.1
      have inside := internal_of_inside cuts g j hit.2 upper
      have eq := Finset.card_le_one_iff.mp (singles _ (selected_mem i)) inside containsLeft
      exact (early.ne eq).elim
    · exact Or.inl equal
    · have following : right ≤ j := by
        change i.val < j.val at late
        change i.val+1 ≤ j.val
        omega
      rcases eq_or_lt_of_le following with equal | later
      · exact Or.inr equal.symm
      · have inside := internal_of_inside cuts g right hitR.2
          ((ordered_run_pair cuts later).trans_lt hit.1)
        have eq := Finset.card_le_one_iff.mp (singles _ (selected_mem i)) containsLeft inside
        have ne : left ≠ right := by
          intro h
          have := congrArg Fin.val h
          change i.val = i.val+1 at this
          omega
        exact (ne eq).elim
  ext s
  simp only [Supports, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases exclusive j hj with equal | equal
    · exact Or.inl (congrArg label equal)
    · exact Or.inr (congrArg label equal)
  · rintro (rfl | rfl)
    · exact ⟨left,hitL,rfl⟩
    · exact ⟨right,hitR,rfl⟩


end FairDivision.BF.Addendum.SmallThreeCutSaturation
