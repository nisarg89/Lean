import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Overlap vectors of a piece made of at most two intervals against unit item cells
`[g, g+1]`. A coordinate is fractional when it lies strictly between `0` and `1`; such a
coordinate forces an endpoint of one of the intervals into its open cell. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints

/-- Clamped position of `point` relative to the unit cell starting at `index`. -/
noncomputable def clipCell (index point : ℝ) : ℝ :=
  max 0 (min 1 (point - index))

/-- Length of the overlap of `[left, right]` with the unit cell at `index`. -/
noncomputable def cellOverlap (index left right : ℝ) : ℝ :=
  clipCell index right - clipCell index left

/-- Overlap vector of a union of two intervals `[l₁, r₁] ∪ [l₂, r₂]` on the cells
`g = 0, …, m-1`. -/
noncomputable def twoIntervalOverlap {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ) (g : Fin m) : ℝ :=
  cellOverlap g.val l₁ r₁ + cellOverlap g.val l₂ r₂

/-- A coordinate is fractional when it lies strictly between `0` and `1`. -/
def IsFractional {m : ℕ} (x : Fin m → ℝ) (g : Fin m) : Prop :=
  0 < x g ∧ x g < 1

private theorem clipCell_eq_zero {index point : ℝ} (h : point ≤ index) :
    clipCell index point = 0 := by
  unfold clipCell
  have hle : min 1 (point - index) ≤ 0 := by
    apply min_le_of_right_le
    linarith
  exact max_eq_left hle

private theorem clipCell_eq_one {index point : ℝ} (h : index + 1 ≤ point) :
    clipCell index point = 1 := by
  unfold clipCell
  have hmin : min 1 (point - index) = 1 := by
    apply min_eq_left
    linarith
  rw [hmin]
  exact max_eq_right zero_le_one

/-- If neither endpoint lies strictly inside the cell `(index, index+1)` and the
interval is ordered, the overlap with the cell is `0` or `1`. -/
theorem cellOverlap_eq_zero_or_one_of_no_endpoint {index left right : ℝ}
    (hlr : left ≤ right)
    (hl : left ∉ Set.Ioo index (index + 1)) (hr : right ∉ Set.Ioo index (index + 1)) :
    cellOverlap index left right = 0 ∨ cellOverlap index left right = 1 := by
  unfold cellOverlap
  have key : ∀ p : ℝ, p ∉ Set.Ioo index (index + 1) → p ≤ index ∨ index + 1 ≤ p := by
    intro p hp
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hp
    exact hp
  rcases key left hl with hl' | hl' <;> rcases key right hr with hr' | hr'
  · left
    rw [clipCell_eq_zero hl', clipCell_eq_zero hr', sub_self]
  · right
    rw [clipCell_eq_zero hl', clipCell_eq_one hr']
    norm_num
  · exfalso
    linarith
  · left
    rw [clipCell_eq_one hl', clipCell_eq_one hr', sub_self]


/-- If neither endpoint of either interval lies strictly inside the cell `(index, index+1)`,
the total overlap is an integer, hence not fractional. -/
theorem sum_not_fractional_of_no_endpoint {index l₁ r₁ l₂ r₂ : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (e₁ : l₁ ∉ Set.Ioo index (index + 1)) (e₂ : r₁ ∉ Set.Ioo index (index + 1))
    (e₃ : l₂ ∉ Set.Ioo index (index + 1)) (e₄ : r₂ ∉ Set.Ioo index (index + 1)) :
    ¬ (0 < cellOverlap index l₁ r₁ + cellOverlap index l₂ r₂ ∧
        cellOverlap index l₁ r₁ + cellOverlap index l₂ r₂ < 1) := by
  rintro ⟨hpos, hlt⟩
  have a := cellOverlap_eq_zero_or_one_of_no_endpoint h₁ e₁ e₂
  have b := cellOverlap_eq_zero_or_one_of_no_endpoint h₂ e₃ e₄
  rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at hpos hlt <;> linarith


/-- A two-interval overlap vector has at most four fractional cells. Each fractional cell
contains an endpoint in its interior, and that endpoint's floor is the cell index. -/
theorem card_fractional_cells_le_four {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ)
    (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂) :
    @Finset.card (Fin m) (@Finset.filter (Fin m) (fun g : Fin m =>
      0 < cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ ∧
      cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ < 1)
      (Classical.decPred _) Finset.univ) ≤ 4 := by
  classical
  have hinj : Function.Injective (fun g : Fin m => ((g.val : ℕ) : ℤ)) := by
    intro a b h
    exact Fin.ext (Int.ofNat.inj h)
  have hsub : (Finset.univ.filter (fun g : Fin m =>
      0 < cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ ∧
      cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ < 1)).image
        (fun g : Fin m => ((g.val : ℕ) : ℤ)) ⊆ {⌊l₁⌋, ⌊r₁⌋, ⌊l₂⌋, ⌊r₂⌋} := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
    have hfrac := (Finset.mem_filter.mp hg).2
    have hfloor : ∀ p : ℝ, p ∈ Set.Ioo (g.val : ℝ) ((g.val : ℝ) + 1) →
        ⌊p⌋ = ((g.val : ℕ) : ℤ) := by
      intro p hp
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hp.1.le, hp.2⟩
    have hcases : l₁ ∈ Set.Ioo (g.val : ℝ) ((g.val : ℝ) + 1) ∨
        r₁ ∈ Set.Ioo (g.val : ℝ) ((g.val : ℝ) + 1) ∨
        l₂ ∈ Set.Ioo (g.val : ℝ) ((g.val : ℝ) + 1) ∨
        r₂ ∈ Set.Ioo (g.val : ℝ) ((g.val : ℝ) + 1) := by
      by_contra hcon
      simp only [not_or] at hcon
      exact sum_not_fractional_of_no_endpoint h₁ h₂ hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2 hfrac
    rcases hcases with h | h | h | h
    · rw [← hfloor l₁ h]; simp
    · rw [← hfloor r₁ h]; simp
    · rw [← hfloor l₂ h]; simp
    · rw [← hfloor r₂ h]; simp
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  exact le_trans (le_of_eq (by congr)) (hcard.trans Finset.card_le_four)


end FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints
