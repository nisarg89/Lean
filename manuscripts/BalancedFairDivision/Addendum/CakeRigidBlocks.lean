import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! Interval geometry and agent 2's value bounds in the rigid block B. -/

open Set

namespace FairDivision.BF.Addendum.CakeRigidBlocks

def boundaryHits (start step : ℝ) (band : Set ℝ) : Prop :=
  start ∈ band ∨ start + step ∈ band ∨ start + 2 * step ∈ band

theorem boundaries_miss_a_band {start step : ℝ} (hstep : 0 ≤ step) :
    ¬ (boundaryHits start step (Ioo 0.04 0.06) ∧
       boundaryHits start step (Ioo 0.44 0.46) ∧
       boundaryHits start step (Ioo 0.94 0.96)) := by
   have hmidpoint : start + step = (start + (start + 2 * step)) / 2 := by linarith
   rintro ⟨hfirst, hmiddle, hlast⟩
   simp only [boundaryHits, mem_Ioo] at hfirst hmiddle hlast
   rcases hfirst with ⟨firstLo, firstHi⟩ | ⟨firstLo, firstHi⟩ | ⟨firstLo, firstHi⟩ <;>
      rcases hmiddle with ⟨midLo, midHi⟩ | ⟨midLo, midHi⟩ | ⟨midLo, midHi⟩ <;>
      rcases hlast with ⟨lastLo, lastHi⟩ | ⟨lastLo, lastHi⟩ | ⟨lastLo, lastHi⟩ <;>
      try linarith only [hstep, firstHi, midLo, midHi, lastLo]
   have hwindow : start + step ∈ Ioo 0.49 0.51 := by
      constructor <;> linarith only [hmidpoint, firstLo, firstHi, lastLo, lastHi]
   linarith only [hwindow.1, midHi]

private theorem not_hits_two_of_gap {left right firstLo firstHi secondLo secondHi : ℝ}
    (hlen : right - left ≤ 1 / 3) (hgap : 1 / 3 < secondLo - firstHi) :
    ¬ ((Icc left right ∩ Icc firstLo firstHi).Nonempty ∧
       (Icc left right ∩ Icc secondLo secondHi).Nonempty) := by
  rintro ⟨⟨first, hfirst, hfirstBand⟩, ⟨second, hsecond, hsecondBand⟩⟩
  linarith only [hlen, hgap, hfirst.1, hfirstBand.2, hsecond.2, hsecondBand.1]

theorem short_interval_hits_at_most_one_band {left right : ℝ} (hlen : right - left ≤ 1 / 3) :
    ¬ ((Icc left right ∩ Icc 0.04 0.06).Nonempty ∧
       (Icc left right ∩ Icc 0.44 0.46).Nonempty) ∧
    ¬ ((Icc left right ∩ Icc 0.04 0.06).Nonempty ∧
       (Icc left right ∩ Icc 0.94 0.96).Nonempty) ∧
    ¬ ((Icc left right ∩ Icc 0.44 0.46).Nonempty ∧
       (Icc left right ∩ Icc 0.94 0.96).Nonempty) := by
  exact ⟨not_hits_two_of_gap hlen (by norm_num), not_hits_two_of_gap hlen (by norm_num),
    not_hits_two_of_gap hlen (by norm_num)⟩

/-- The four possible pieces of B, including a possibly degenerate prefix or suffix. -/
def blockPieces (start step : ℝ) : Set (Set ℝ) :=
   {Icc 0 start, Icc start (start + step), Icc (start + step) (start + 2 * step),
      Icc (start + 2 * step) 1}

private theorem untouched_band_subset_piece {start step low high : ℝ}
      (hlow : 0 ≤ low) (hhigh : high ≤ 1)
      (hmiss : ¬ boundaryHits start step (Ioo low high)) :
      ∃ piece ∈ blockPieces start step, Icc low high ⊆ piece := by
   have side (point : ℝ) (hout : point ∉ Ioo low high) : point ≤ low ∨ high ≤ point := by
      by_cases hlo : point ≤ low
      · exact Or.inl hlo
      · exact Or.inr (le_of_not_gt fun hhi => hout ⟨lt_of_not_ge hlo, hhi⟩)
   rcases side start (fun h => hmiss (Or.inl h)) with hstart | hstart
   ·
      rcases side (start + step) (fun h => hmiss (Or.inr (Or.inl h))) with hmid | hmid
      ·
         rcases side (start + 2 * step) (fun h => hmiss (Or.inr (Or.inr h))) with hend | hend
         · exact ⟨_, by simp [blockPieces], Icc_subset_Icc hend hhigh⟩
         · exact ⟨_, by simp [blockPieces], Icc_subset_Icc hmid hend⟩
      · exact ⟨_, by simp [blockPieces], Icc_subset_Icc hstart hmid⟩
   · exact ⟨_, by simp [blockPieces], Icc_subset_Icc hlow hstart⟩

/-- Agent 2's unnormalized value of each of the three bands in B. -/
noncomputable def bandMass : ℝ := 1 / 4 + 1 / 10000

/-- If agent 2 takes H, comparison with the holder of a whole band forces value at least t. -/
theorem bandMass_le_agent2_value_in_H {start step ownValue : ℝ} (hstep : 0 ≤ step)
      (value : Set ℝ → ℝ)
      (hfull : ∀ piece, (Icc 0.04 0.06 ⊆ piece ∨ Icc 0.44 0.46 ⊆ piece ∨
         Icc 0.94 0.96 ⊆ piece) → bandMass ≤ value piece)
      (henvy : ∀ piece ∈ blockPieces start step, value piece ≤ ownValue) :
      bandMass ≤ ownValue := by
   by_cases hfirst : boundaryHits start step (Ioo 0.04 0.06)
   ·
      by_cases hmiddle : boundaryHits start step (Ioo 0.44 0.46)
      ·
         have hlast : ¬ boundaryHits start step (Ioo 0.94 0.96) :=
            fun h => boundaries_miss_a_band hstep ⟨hfirst, hmiddle, h⟩
         obtain ⟨piece, hpiece, hband⟩ := untouched_band_subset_piece
            (by norm_num) (by norm_num) hlast
         exact (hfull piece (Or.inr (Or.inr hband))).trans (henvy piece hpiece)
      ·
         obtain ⟨piece, hpiece, hband⟩ := untouched_band_subset_piece
            (by norm_num) (by norm_num) hmiddle
         exact (hfull piece (Or.inr (Or.inl hband))).trans (henvy piece hpiece)
   ·
      obtain ⟨piece, hpiece, hband⟩ := untouched_band_subset_piece
         (by norm_num) (by norm_num) hfirst
      exact (hfull piece (Or.inl hband)).trans (henvy piece hpiece)

theorem agent2_length_in_B_le_one_third {left right firstLength secondLength : ℝ}
      (hfirst : right - left ≤ firstLength) (hsecond : right - left ≤ secondLength)
      (hbudget : right - left + firstLength + secondLength ≤ 1) : right - left ≤ 1 / 3 := by
   linarith only [hfirst, hsecond, hbudget]

/-- If agent 2 takes B, her three band contributions sum to at most t. -/
theorem agent2_value_in_B_le_bandMass {left right firstLength secondLength : ℝ}
      {firstValue middleValue lastValue : ℝ}
      (hfirstLength : right - left ≤ firstLength) (hsecondLength : right - left ≤ secondLength)
      (hbudget : right - left + firstLength + secondLength ≤ 1)
      (hfirstCap : firstValue ≤ bandMass) (hmiddleCap : middleValue ≤ bandMass)
      (hlastCap : lastValue ≤ bandMass)
      (hfirstMiss : ¬ (Icc left right ∩ Icc 0.04 0.06).Nonempty → firstValue ≤ 0)
      (hmiddleMiss : ¬ (Icc left right ∩ Icc 0.44 0.46).Nonempty → middleValue ≤ 0)
      (hlastMiss : ¬ (Icc left right ∩ Icc 0.94 0.96).Nonempty → lastValue ≤ 0) :
      firstValue + middleValue + lastValue ≤ bandMass := by
   obtain ⟨hfirstMiddle, hfirstLast, hmiddleLast⟩ := short_interval_hits_at_most_one_band
      (agent2_length_in_B_le_one_third hfirstLength hsecondLength hbudget)
   by_cases hfirst : (Icc left right ∩ Icc 0.04 0.06).Nonempty
   ·
      have hmiddle := hmiddleMiss (fun h => hfirstMiddle ⟨hfirst, h⟩)
      have hlast := hlastMiss (fun h => hfirstLast ⟨hfirst, h⟩)
      linarith only [hfirstCap, hmiddle, hlast]
   ·
      have hfirstZero := hfirstMiss hfirst
      by_cases hmiddle : (Icc left right ∩ Icc 0.44 0.46).Nonempty
      ·
         have hlast := hlastMiss (fun h => hmiddleLast ⟨hmiddle, h⟩)
         linarith only [hfirstZero, hmiddleCap, hlast]
      · linarith only [hfirstZero, hmiddleMiss hmiddle, hlastCap]


end FairDivision.BF.Addendum.CakeRigidBlocks
