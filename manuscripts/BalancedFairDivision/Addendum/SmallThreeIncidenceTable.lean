import BalancedFairDivision.Addendum.Definitions

/-! Counting item intersections with strictly ordered positive runs. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.SmallThreeIncidenceTable

structure OrderedCuts (m k : ℕ) where
  coord : Fin (k + 1) → ℝ
  ordered : StrictMono coord
  start : coord 0 = 0
  finish : coord (Fin.last k) = m

def Hits {m k : ℕ} (cuts : OrderedCuts m k) (g : Fin m) (i : Fin k) : Prop :=
  cuts.coord i.castSucc < (g.val : ℝ) + 1 ∧ (g.val : ℝ) < cuts.coord i.succ

def Supports {m k : ℕ} (cuts : OrderedCuts m k) (label : Fin k → Fin 3) (g : Fin m) :
    Finset (Fin 3) := by
  classical
  exact (Finset.univ.filter (Hits cuts g)).image label

def InternalCuts {m k : ℕ} (cuts : OrderedCuts m k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => cuts.coord i.succ < m

def CutsInItem {m k : ℕ} (cuts : OrderedCuts m k) (g : Fin m) : Finset (Fin k) := by
  classical
  exact (InternalCuts cuts).filter fun i =>
    (g.val : ℝ) < cuts.coord i.succ ∧ cuts.coord i.succ < (g.val : ℝ) + 1

private theorem item_end_le {m : ℕ} (g : Fin m) : (g.val : ℝ) + 1 ≤ (m : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt g.isLt

private theorem ordered_run_pair {m k : ℕ} (cuts : OrderedCuts m k) {i j : Fin k}
    (h : i < j) : cuts.coord i.succ ≤ cuts.coord j.castSucc :=
  cuts.ordered.monotone (by change i.val + 1 ≤ j.val; omega)

theorem support_card_le_cut_card {m k : ℕ} (cuts : OrderedCuts m k) (label : Fin k → Fin 3)
    (g : Fin m) : (Supports cuts label g).card ≤ (CutsInItem cuts g).card + 1 := by
  classical
  let runs := Finset.univ.filter (Hits cuts g)
  let interior (i : Fin k) := cuts.coord i.succ < (g.val : ℝ) + 1
  have counted : (runs.filter interior).card + (runs.filter fun i => ¬interior i).card =
      runs.card := Finset.card_filter_add_card_filter_not interior
  have first : runs.filter interior ⊆ CutsInItem cuts g := by
    intro i membership
    obtain ⟨hit,inside⟩ := Finset.mem_filter.mp membership
    have hits := (Finset.mem_filter.mp hit).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,inside.trans_le (item_end_le g)⟩,hits.2,inside⟩
  have second : (runs.filter fun i => ¬interior i).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra different
    obtain ⟨hi, notEarlyI⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, notEarlyJ⟩ := Finset.mem_filter.mp hj
    have leftI := (Finset.mem_filter.mp hi).2.1
    have leftJ := (Finset.mem_filter.mp hj).2.1
    rcases lt_or_gt_of_ne different with ij | ji
    · exact notEarlyI ((ordered_run_pair cuts ij).trans_lt leftJ)
    · exact notEarlyJ ((ordered_run_pair cuts ji).trans_lt leftI)
  have partBound := Finset.card_le_card first
  have imageBound : (Supports cuts label g).card ≤ runs.card := Finset.card_image_le
  omega

private theorem internal_card {m k : ℕ} (hk : 1 ≤ k) (cuts : OrderedCuts m k) :
    (InternalCuts cuts).card ≤ k - 1 := by
  classical
  let last : Fin k := ⟨k-1, by omega⟩
  have last_ends : cuts.coord last.succ = (m : ℝ) := by
    have index : last.succ = Fin.last k := Fin.ext (by dsimp [last]; omega)
    rw [index,cuts.finish]
  have subset : InternalCuts cuts ⊆ Finset.univ.erase last := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    have below := (Finset.mem_filter.mp hi).2
    rw [last_ends] at below
    exact (lt_irrefl _ below)
  have h := Finset.card_le_card subset
  simpa [Finset.card_erase_of_mem (Finset.mem_univ last)] using h

private theorem cuts_disjoint {m k : ℕ} (cuts : OrderedCuts m k) {a b : Fin m} (ne : a ≠ b) :
    Disjoint (CutsInItem cuts a) (CutsInItem cuts b) := by
  classical
  refine Finset.disjoint_left.mpr (fun i ha hb => ?_)
  obtain ⟨la,ua⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨lb,ub⟩ := (Finset.mem_filter.mp hb).2
  rcases lt_or_gt_of_ne ne with ab | ba
  · have adjacent : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt ab
    linarith
  · have adjacent : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast Nat.succ_le_of_lt ba
    linarith

private theorem cuts_union_card {m k : ℕ} (cuts : OrderedCuts m k) (items : Finset (Fin m)) :
    (items.biUnion (CutsInItem cuts)).card = ∑ g ∈ items, (CutsInItem cuts g).card :=
  Finset.card_biUnion (fun _ _ _ _ different => cuts_disjoint cuts different)

private theorem cuts_union_subset {m k : ℕ} (cuts : OrderedCuts m k) (items : Finset (Fin m)) :
    items.biUnion (CutsInItem cuts) ⊆ InternalCuts cuts := by
  intro i hi
  obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hi
  exact (Finset.mem_filter.mp hg).1

theorem cut_budget {m k : ℕ} (hk : 1 ≤ k) (cuts : OrderedCuts m k)
    (items : Finset (Fin m)) :
    (∑ g ∈ items, (CutsInItem cuts g).card) ≤ k - 1 := by
  rw [← cuts_union_card]
  exact (Finset.card_le_card (cuts_union_subset cuts items)).trans (internal_card hk cuts)

theorem every_run_touches_partial {m k : ℕ} (hk : 2 ≤ k)
    (cuts : OrderedCuts m k) (label : Fin k → Fin 3) (items : Finset (Fin m))
    (hcard : items.card = k - 1)
    (hpartial : ∀ g ∈ items, 2 ≤ (Supports cuts label g).card) :
    ∀ i : Fin k, ∃ g ∈ items, Hits cuts g i := by
  classical
  have support_g g (hg : g ∈ items) : 1 ≤ (CutsInItem cuts g).card := by
    have minimum := hpartial g hg
    have upper := support_card_le_cut_card cuts label g
    omega
  have many : items.card ≤ (items.biUnion (CutsInItem cuts)).card := by
    rw [cuts_union_card]
    simpa using Finset.sum_le_sum (s := items) (f := fun _ => (1 : ℕ)) support_g
  have allInternal : items.biUnion (CutsInItem cuts) = InternalCuts cuts :=
    Finset.eq_of_subset_of_card_le (cuts_union_subset cuts items)
      ((internal_card (by omega) cuts).trans (hcard ▸ many))
  have cutCovered (i : Fin k) (hi : i.val + 1 < k) :
      ∃ g ∈ items, (g.val : ℝ) < cuts.coord i.succ ∧
        cuts.coord i.succ < (g.val : ℝ) + 1 := by
    have beforeEnd : i.succ < Fin.last k := hi
    have scoreBefore : cuts.coord i.succ < (m : ℝ) :=
      (cuts.ordered beforeEnd).trans_eq cuts.finish
    have internal : i ∈ InternalCuts cuts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,scoreBefore⟩
    rw [← allInternal] at internal
    obtain ⟨j,hj,inside⟩ := Finset.mem_biUnion.mp internal
    exact ⟨j,hj,(Finset.mem_filter.mp inside).2⟩
  intro i
  by_cases earlier : i.val + 1 < k
  · obtain ⟨g,hg,lower,upper⟩ := cutCovered i earlier
    exact ⟨g,hg,(cuts.ordered (by change i.val < i.val + 1; omega)).trans upper,lower⟩
  · let predecessor : Fin k := ⟨i.val-1, by have := i.isLt; omega⟩
    have prevInternal : predecessor.val + 1 < k := by
      have := i.isLt
      dsimp [predecessor]
      omega
    obtain ⟨g,hg,lower,upper⟩ := cutCovered predecessor prevInternal
    have eq : predecessor.succ = i.castSucc := Fin.ext (by dsimp [predecessor]; omega)
    rw [eq] at lower upper
    exact ⟨g,hg,upper,lower.trans (cuts.ordered (by change i.val < i.val + 1; omega))⟩


end FairDivision.BF.Addendum.SmallThreeIncidenceTable
