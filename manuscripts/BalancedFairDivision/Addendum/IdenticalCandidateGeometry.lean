import BalancedFairDivision.Addendum.IdenticalHeadlineFullBlocks
import BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete

/-! The real-cell geometry of a candidate of a fixed two-interval overlap vector.
A cell can belong to the support of both components; the two blocks need not be disjoint. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalCandidateGeometry

open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints
open FairDivision.BF.Addendum.IdenticalHeadlineFaceCore (clipCell_mem_unit cellOverlap_mem_unit
  pieceOverlap_mem_unit)
open FairDivision.BF.Addendum.IdenticalHeadlineFullBlocks (cellOverlap_eq_one_iff)
open BalancedFairDivision.Addendum.IdenticalHeadlineEndpointDelete (TwoBlocks)

private theorem endpoints_of_cellOverlap_pos {i l r : ℝ} (h : 0 < cellOverlap i l r) :
    l < i + 1 ∧ i < r := by
  unfold cellOverlap at h
  constructor
  · apply lt_of_not_ge
    intro hl
    have hclip : clipCell i l = 1 := by
      unfold clipCell
      rw [min_eq_left (show (1 : ℝ) ≤ l - i by linarith)]
      exact max_eq_right zero_le_one
    linarith [(clipCell_mem_unit i r).2]
  · apply lt_of_not_ge
    intro hr
    have hclip : clipCell i r = 0 := by
      unfold clipCell
      exact max_eq_left (min_le_of_right_le (by linarith))
    linarith [(clipCell_mem_unit i l).1]

private theorem candidate_component_ordConnected {m : ℕ} {l r : ℝ} (hlr : l ≤ r)
    (C : Set (Fin m)) (hfull : ∀ g : Fin m, cellOverlap (g.val : ℝ) l r = 1 → g ∈ C) :
    (C ∩ {g : Fin m | 0 < cellOverlap (g.val : ℝ) l r}).OrdConnected := by
  constructor
  intro a ha b hb g hg
  obtain ⟨hag, hgb⟩ := hg
  by_cases hga : g = a
  · simpa only [hga] using ha
  by_cases hge : g = b
  · simpa only [hge] using hb
  have ha' := endpoints_of_cellOverlap_pos ha.2
  have hb' := endpoints_of_cellOverlap_pos hb.2
  have h₁ : (a.val : ℝ) + 1 ≤ (g.val : ℝ) := by
    have hlt : a < g := lt_of_le_of_ne hag (Ne.symm hga)
    exact_mod_cast (Nat.succ_le_of_lt (show a.val < g.val from hlt))
  have h₂ : (g.val : ℝ) + 1 ≤ (b.val : ℝ) := by
    have hlt : g < b := lt_of_le_of_ne hgb hge
    exact_mod_cast (Nat.succ_le_of_lt (show g.val < b.val from hlt))
  have hgfull : cellOverlap (g.val : ℝ) l r = 1 :=
    (cellOverlap_eq_one_iff hlr).2 ⟨ha'.1.le.trans h₁, h₂.trans hb'.2.le⟩
  refine ⟨hfull g hgfull, ?_⟩
  change 0 < cellOverlap (g.val : ℝ) l r
  rw [hgfull]
  exact zero_lt_one

/-- Every set that contains the full cells and uses only positive-overlap cells of a fixed
ordered two-interval piece satisfies the same `TwoBlocks` predicate as endpoint deletion. -/
theorem twoBlocks_of_candidate {m : ℕ} {l₁ r₁ l₂ r₂ : ℝ}
    (h₁ : l₁ ≤ r₁) (hsep : r₁ ≤ l₂) (h₂ : l₂ ≤ r₂) (C : Set (Fin m))
    (hfull : {g | twoIntervalOverlap l₁ r₁ l₂ r₂ g = 1} ⊆ C)
    (hsupp : C ⊆ {g | 0 < twoIntervalOverlap l₁ r₁ l₂ r₂ g}) : TwoBlocks C := by
  have upper (g : Fin m) :
      cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ ≤ 1 :=
    (pieceOverlap_mem_unit h₁ h₂ hsep g).2
  have full₁ (g : Fin m) (hg : cellOverlap (g.val : ℝ) l₁ r₁ = 1) : g ∈ C := by
    apply hfull
    change cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ = 1
    linarith [upper g, (cellOverlap_mem_unit (i := (g.val : ℝ)) h₂).1]
  have full₂ (g : Fin m) (hg : cellOverlap (g.val : ℝ) l₂ r₂ = 1) : g ∈ C := by
    apply hfull
    change cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ = 1
    linarith [upper g, (cellOverlap_mem_unit (i := (g.val : ℝ)) h₁).1]
  refine ⟨C ∩ {g | 0 < cellOverlap (g.val : ℝ) l₁ r₁},
    C ∩ {g | 0 < cellOverlap (g.val : ℝ) l₂ r₂}, ?_,
    candidate_component_ordConnected h₁ C full₁, candidate_component_ordConnected h₂ C full₂⟩
  ext g
  constructor
  · intro hg
    have hp : 0 < cellOverlap (g.val : ℝ) l₁ r₁ + cellOverlap (g.val : ℝ) l₂ r₂ := hsupp hg
    rcases lt_or_ge 0 (cellOverlap (g.val : ℝ) l₁ r₁) with h | h
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, by
        change 0 < cellOverlap (g.val : ℝ) l₂ r₂
        linarith⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- Candidates for the same overlap vector retain the two-block property on intersection. -/
theorem twoBlocks_inter_of_candidates {m : ℕ} {l₁ r₁ l₂ r₂ : ℝ}
    (h₁ : l₁ ≤ r₁) (hsep : r₁ ≤ l₂) (h₂ : l₂ ≤ r₂) (A B : Set (Fin m))
    (hAfull : {g | twoIntervalOverlap l₁ r₁ l₂ r₂ g = 1} ⊆ A)
    (hAsupp : A ⊆ {g | 0 < twoIntervalOverlap l₁ r₁ l₂ r₂ g})
    (hBfull : {g | twoIntervalOverlap l₁ r₁ l₂ r₂ g = 1} ⊆ B)
    (_hBsupp : B ⊆ {g | 0 < twoIntervalOverlap l₁ r₁ l₂ r₂ g}) : TwoBlocks (A ∩ B) :=
  twoBlocks_of_candidate h₁ hsep h₂ (A ∩ B)
    (fun _ hg => ⟨hAfull hg, hBfull hg⟩) (fun _ hg => hAsupp hg.1)


end BalancedFairDivision.Addendum.IdenticalCandidateGeometry
