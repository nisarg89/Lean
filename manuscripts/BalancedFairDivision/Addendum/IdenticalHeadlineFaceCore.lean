import BalancedFairDivision.Addendum.IdenticalHeadlineOverlapEndpoints

/-! Face core for a two-interval piece. For the overlap vector `x g = cellOverlap g l₁ r₁ +
cellOverlap g l₂ r₂` of a piece with two intervals, the full cells `{g : x g = 1}` and the
fractional cells `{g : 0 < x g < 1}` are the only cells a candidate basis of the fixed face
can disagree on. This file records the fractional-cell bound for candidate bases. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineFaceCore

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints

/-- Overlap of a two-interval piece with the cell `g`. -/
noncomputable def pieceOverlap {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ) (g : Fin m) : ℝ :=
  cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂

/-- The full cells of the piece. -/
noncomputable def fullCells {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun g => pieceOverlap l₁ r₁ l₂ r₂ g = 1)

/-- The fractional cells of the piece. -/
noncomputable def fractionalCells {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun g => 0 < pieceOverlap l₁ r₁ l₂ r₂ g ∧ pieceOverlap l₁ r₁ l₂ r₂ g < 1)

/-- A candidate basis restricted to the fractional cells has at most four elements,
because the fractional cells of a two-interval piece number at most four. -/
theorem card_candidate_fractional_le_four {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ)
    (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂) (B : Finset (Fin m)) :
    (B ∩ fractionalCells l₁ r₁ l₂ r₂).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
  have hbound := card_fractional_cells_le_four (m := m) l₁ r₁ l₂ r₂ h₁ h₂
  unfold fractionalCells pieceOverlap
  convert hbound using 2
  congr 1


/-- Face hypothesis for a candidate `B`: every full cell is in `B` and no zero cell is. -/
def IsFaceCandidate {m : ℕ} (x : Fin m → ℝ) (B : Finset (Fin m)) : Prop :=
  (∀ g, x g = 1 → g ∈ B) ∧ (∀ g, x g = 0 → g ∉ B)

theorem clipCell_mem_unit (i p : ℝ) : 0 ≤ clipCell i p ∧ clipCell i p ≤ 1 := by
  unfold clipCell
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clipCell_mono (i : ℝ) : Monotone (clipCell i) := by
  intro a b hab
  unfold clipCell
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem cellOverlap_mem_unit {i l r : ℝ} (hlr : l ≤ r) :
    0 ≤ cellOverlap i l r ∧ cellOverlap i l r ≤ 1 := by
  unfold cellOverlap
  have hmono := clipCell_mono i hlr
  have hl := clipCell_mem_unit i l
  have hr := clipCell_mem_unit i r
  constructor <;> linarith

theorem pieceOverlap_mem_unit {m : ℕ} {l₁ r₁ l₂ r₂ : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (hdisj : r₁ ≤ l₂) (g : Fin m) :
    0 ≤ pieceOverlap l₁ r₁ l₂ r₂ g ∧ pieceOverlap l₁ r₁ l₂ r₂ g ≤ 1 := by
  unfold pieceOverlap
  have a := cellOverlap_mem_unit (i := (g.val : ℝ)) h₁
  have b := cellOverlap_mem_unit (i := (g.val : ℝ)) h₂
  have hmono := clipCell_mono (g.val : ℝ) hdisj
  unfold cellOverlap at a b hmono ⊢
  have hl1 := clipCell_mem_unit (g.val : ℝ) l₁
  have hr2 := clipCell_mem_unit (g.val : ℝ) r₂
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- For a candidate `B` of the face of a two-interval piece with disjoint intervals, `B`
contains all full cells, and every other member of `B` is a fractional cell. Hence the real
part of `B` is the full-cell set together with a subset of the fractional cells. -/
theorem face_candidate_real_part {m : ℕ} (l₁ r₁ l₂ r₂ : ℝ) (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (hdisj : r₁ ≤ l₂) (B : Finset (Fin m))
    (hB : IsFaceCandidate (pieceOverlap l₁ r₁ l₂ r₂) B) :
    fullCells l₁ r₁ l₂ r₂ ⊆ B ∧
      B = fullCells l₁ r₁ l₂ r₂ ∪ (B ∩ fractionalCells l₁ r₁ l₂ r₂) := by
  have hsub : fullCells l₁ r₁ l₂ r₂ ⊆ B := by
    intro g hg
    exact hB.1 g (Finset.mem_filter.mp hg).2
  refine ⟨hsub, ?_⟩
  ext g
  constructor
  · intro hg
    by_cases h1 : pieceOverlap l₁ r₁ l₂ r₂ g = 1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · have h0 : pieceOverlap l₁ r₁ l₂ r₂ g ≠ 0 := fun h0 => hB.2 g h0 hg
      obtain ⟨hn, hu⟩ := pieceOverlap_mem_unit h₁ h₂ hdisj g
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hg, ?_⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hn (Ne.symm h0),
        lt_of_le_of_ne hu h1⟩
  · intro hg
    rcases Finset.mem_union.mp hg with h | h
    · exact hsub h
    · exact (Finset.mem_inter.mp h).1


end FairDivision.BF.Addendum.IdenticalHeadlineFaceCore
