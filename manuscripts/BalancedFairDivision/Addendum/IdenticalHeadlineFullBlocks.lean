import BalancedFairDivision.Addendum.IdenticalHeadlineFaceCore

/-! Claim 1 of the face core: the full cells `{g : overlap g = 1}` of a piece with at most two
intervals form at most two order-convex blocks. For a single interval `[l, r]`, cell `g` has
overlap `1` exactly when `l ≤ g` and `g + 1 ≤ r`. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineFullBlocks

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints
open FairDivision.BF.Addendum.IdenticalHeadlineFaceCore

/-- The cells lying entirely inside `[l, r]`. -/
noncomputable def cellBlock {m : ℕ} (l r : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun g : Fin m => l ≤ (g.val : ℝ) ∧ (g.val : ℝ) + 1 ≤ r)

/-- A cell block is order-convex in the item order. -/
theorem cellBlock_convex {m : ℕ} (l r : ℝ) {a b c : Fin m} (ha : a ∈ cellBlock l r)
    (hc : c ∈ cellBlock l r) (hab : a ≤ b) (hbc : b ≤ c) : b ∈ cellBlock l r := by
  unfold cellBlock at ha hc ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
  have hab' : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
  have hbc' : (b.val : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hbc
  constructor
  · linarith [ha.1]
  · linarith [hc.2]

/-- A point at or below the cell index has clipped position `0`. -/
private theorem clipCell_of_le {index point : ℝ} (h : point ≤ index) :
    clipCell index point = 0 := by
  unfold clipCell
  apply max_eq_left
  exact min_le_of_right_le (by linarith)

/-- A point at or above the cell's upper edge has clipped position `1`. -/
private theorem clipCell_of_ge {index point : ℝ} (h : index + 1 ≤ point) :
    clipCell index point = 1 := by
  unfold clipCell
  rw [min_eq_left (show (1 : ℝ) ≤ point - index by linarith)]
  exact max_eq_right zero_le_one

/-- A point strictly inside the cell has clipped position strictly between `0` and `1`. -/
private theorem clipCell_mem_open {index point : ℝ} (h₁ : index < point) (h₂ : point < index + 1) :
    0 < clipCell index point ∧ clipCell index point < 1 := by
  unfold clipCell
  have hpos : 0 < point - index := by linarith
  have hlt : point - index < 1 := by linarith
  rw [min_eq_right hlt.le]
  exact ⟨by rw [max_eq_right hpos.le]; exact hpos, by rw [max_eq_right hpos.le]; exact hlt⟩

/-- For a single interval, the cell overlap equals one exactly on the block of cells inside it. -/
theorem cellOverlap_eq_one_iff {index left right : ℝ} (hlr : left ≤ right) :
    cellOverlap index left right = 1 ↔ left ≤ index ∧ index + 1 ≤ right := by
  constructor
  · intro h
    unfold cellOverlap at h
    by_cases hl : left ≤ index
    · by_cases hr : index + 1 ≤ right
      · exact ⟨hl, hr⟩
      · exfalso
        push_neg at hr
        have hlt : right < index + 1 := hr
        have hr' : clipCell index right < 1 := by
          unfold clipCell
          have hpos : right - index < 1 := by linarith
          rw [min_eq_right hpos.le]
          exact max_lt zero_lt_one (by linarith [hpos])
        have hl0 : clipCell index left = 0 := clipCell_of_le hl
        linarith
    · exfalso
      push_neg at hl
      have hl1 : clipCell index left ≥ 0 := by
        unfold clipCell
        exact le_max_left _ _
      have hlo : clipCell index left ≤ clipCell index right := by
        unfold clipCell
        exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
      by_cases hr : index + 1 ≤ right
      · have hr1 : clipCell index right = 1 := clipCell_of_ge hr
        have hl_pos : 0 < clipCell index left := by
          by_cases hin : left < index + 1
          · exact (clipCell_mem_open hl hin).1
          · exfalso
            push_neg at hin
            have : clipCell index left = 1 := clipCell_of_ge hin
            linarith
        linarith
      · exfalso
        push_neg at hr
        have hr' : clipCell index right < 1 := by
          unfold clipCell
          have hpos : right - index < 1 := by linarith
          rw [min_eq_right hpos.le]
          exact max_lt zero_lt_one (by linarith [hpos])
        linarith [hl1, hlo, hr']
  · rintro ⟨hl, hr⟩
    unfold cellOverlap
    rw [clipCell_of_ge hr, clipCell_of_le hl]
    norm_num


end FairDivision.BF.Addendum.IdenticalHeadlineFullBlocks
