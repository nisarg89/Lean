import FairDivision.Cake.OrderedCutIncidence

/-! Whole items in the five active runs are exact integer intervals. -/

set_option autoImplicit false

namespace FairDivision.Cake.OrderedCutIncidence.FiveInteriors

open FairDivision.Cake.OrderedCutIncidence

def fiveInterior {m : ℕ} (item : Fin 4 → Fin m) : Fin 5 → Finset (Fin m) :=
  ![itemInterval m 0 (item 0).val,
    itemInterval m ((item 0).val + 1) (item 1).val,
    itemInterval m ((item 1).val + 1) (item 2).val,
    itemInterval m ((item 2).val + 1) (item 3).val,
    itemInterval m ((item 3).val + 1) m]

private theorem item_before_cut {g j : ℕ} (different : g ≠ j) {x : ℝ}
    (inside : (j : ℝ) < x ∧ x < (j : ℝ) + 1) : (g : ℝ) < x ↔ g < j := by
  by_cases before : g < j
  · have le : (g : ℝ) ≤ j := by exact_mod_cast before.le
    exact iff_of_true (le.trans_lt inside.1) before
  · have after : j+1 ≤ g := by omega
    have le : (j : ℝ)+1 ≤ g := by exact_mod_cast after
    exact iff_of_false (not_lt_of_ge (inside.2.le.trans le)) before

private theorem cut_before_item_end {g j : ℕ} (different : g ≠ j) {x : ℝ}
    (inside : (j : ℝ) < x ∧ x < (j : ℝ) + 1) : x < (g : ℝ) + 1 ↔ j + 1 ≤ g := by
  by_cases after : j + 1 ≤ g
  · have le : (j : ℝ)+1 ≤ g := by exact_mod_cast after
    exact iff_of_true (inside.2.trans (lt_add_of_le_of_pos le zero_lt_one)) after
  · have before : g+1 ≤ j := by omega
    have le : (g : ℝ)+1 ≤ j := by exact_mod_cast before
    exact iff_of_false (not_lt_of_ge (le.trans inside.1.le)) after

theorem hit_iff_interior {m : ℕ} (cuts : OrderedCuts m 5) (item : Fin 4 → Fin m)
    (bounds : ∀ i, ((item i).val : ℝ) < cuts.coord i.castSucc.succ ∧
      cuts.coord i.castSucc.succ < ((item i).val : ℝ) + 1)
    (g : Fin m) (outside : ∀ i, g ≠ item i) (i : Fin 5) :
    Hits cuts g i ↔ g ∈ fiveInterior item i := by
  have support (j : Fin 4) : g.val ≠ (item j).val := fun eq => outside j (Fin.ext eq)
  have before (j : Fin 4) : (g.val : ℝ) < cuts.coord j.castSucc.succ ↔ g.val < (item j).val :=
    item_before_cut (support j) (bounds j)
  have after (j : Fin 4) :
      cuts.coord j.castSucc.succ < (g.val : ℝ)+1 ↔ (item j).val+1 ≤ g.val :=
    cut_before_item_end (support j) (bounds j)
  have gPos : (0 : ℝ) < (g.val : ℝ)+1 := by positivity
  have gLt : (g.val : ℝ) < (m : ℝ) := by exact_mod_cast g.isLt
  fin_cases i
  · change (cuts.coord 0 < (g.val : ℝ)+1 ∧ (g.val : ℝ) < cuts.coord 1) ↔
      g ∈ itemInterval m 0 (item 0).val
    rw [cuts.start]
    have cutoff : (g.val : ℝ) < cuts.coord 1 ↔ g.val < (item 0).val := before 0
    simp [itemInterval, gPos, cutoff]
  · change (cuts.coord 1 < (g.val : ℝ)+1 ∧ (g.val : ℝ) < cuts.coord 2) ↔
      g ∈ itemInterval m ((item 0).val+1) (item 1).val
    have lb : cuts.coord 1 < (g.val : ℝ)+1 ↔ (item 0).val+1 ≤ g.val := after 0
    have ub : (g.val : ℝ) < cuts.coord 2 ↔ g.val < (item 1).val := before 1
    simp [itemInterval, lb, ub]
  · change (cuts.coord 2 < (g.val : ℝ)+1 ∧ (g.val : ℝ) < cuts.coord 3) ↔
      g ∈ itemInterval m ((item 1).val+1) (item 2).val
    have lb : cuts.coord 2 < (g.val : ℝ)+1 ↔ (item 1).val+1 ≤ g.val := after 1
    have ub : (g.val : ℝ) < cuts.coord 3 ↔ g.val < (item 2).val := before 2
    simp [itemInterval, lb, ub]
  · change (cuts.coord 3 < (g.val : ℝ)+1 ∧ (g.val : ℝ) < cuts.coord 4) ↔
      g ∈ itemInterval m ((item 2).val+1) (item 3).val
    have lb : cuts.coord 3 < (g.val : ℝ)+1 ↔ (item 2).val+1 ≤ g.val := after 2
    have ub : (g.val : ℝ) < cuts.coord 4 ↔ g.val < (item 3).val := before 3
    simp [itemInterval, lb, ub]
  · change (cuts.coord 4 < (g.val : ℝ)+1 ∧ (g.val : ℝ) < cuts.coord (Fin.last 5)) ↔
      g ∈ itemInterval m ((item 3).val+1) m
    rw [cuts.finish]
    have cutoff : cuts.coord 4 < (g.val : ℝ)+1 ↔ (item 3).val+1 ≤ g.val := after 3
    simp [itemInterval, gLt, g.isLt, cutoff]

theorem cut_outside_interior {m : ℕ} (item : Fin 4 → Fin m) (hitem : StrictMono item)
    (i : Fin 4) (j : Fin 5) : item i ∉ fiveInterior item j := by
  have a : (item 0).val < (item 1).val := hitem (by decide)
  have b : (item 1).val < (item 2).val := hitem (by decide)
  have c : (item 2).val < (item 3).val := hitem (by decide)
  fin_cases i <;> fin_cases j <;> simp [fiveInterior,itemInterval] <;> omega


end FairDivision.Cake.OrderedCutIncidence.FiveInteriors
