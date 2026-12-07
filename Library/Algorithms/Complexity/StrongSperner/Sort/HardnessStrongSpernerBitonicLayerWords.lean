import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackTrace
import Mathlib.Tactic

/-!
# Exact numeric layer traversed by the physical schedule generator

Each compare or cross task visits `i = 0, ..., 2^level - 1`. The
formula below matches the fixed RAM expressions in `emitLayer` and
the corresponding ordered task list.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerWords

open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicNumericSchedule

def compareCandidate (level offset i : ℕ) :
    ℕ × ℕ :=
  (offset + i,
    offset + i + 2 ^ level)

def crossCandidate (level offset i : ℕ) :
    ℕ × ℕ :=
  (offset + i,
    offset +
      (2 * 2 ^ level - 1 - i))

def compareLayerWords (level offset : ℕ) :
    List (ℕ × ℕ) :=
  (List.finRange (2 ^ level)).map
    (fun i => compareCandidate level offset i.val)

def crossLayerWords (level offset : ℕ) :
    List (ℕ × ℕ) :=
  (List.finRange (2 ^ level)).map
    (fun i => crossCandidate level offset i.val)

theorem compareLayerWords_eq_task
    (level offset : ℕ) :
    compareLayerWords level offset =
      taskPairs (.compare level offset) := by
  simp [compareLayerWords, compareCandidate,
    taskPairs, comparePairs, shiftPairs,
    List.map_map, Nat.add_assoc]

theorem crossLayerWords_eq_task
    (level offset : ℕ) :
    crossLayerWords level offset =
      taskPairs (.cross level offset) := by
  simp [crossLayerWords, crossCandidate,
    taskPairs, crossPairs, shiftPairs,
    List.map_map, Nat.pow_succ,
    Nat.mul_comm]

theorem compareLayerWords_length
    (level offset : ℕ) :
    (compareLayerWords level offset).length =
      2 ^ level := by
  simp [compareLayerWords]

theorem crossLayerWords_length
    (level offset : ℕ) :
    (crossLayerWords level offset).length =
      2 ^ level := by
  simp [crossLayerWords]

theorem compareLayerWords_at
    (level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (compareLayerWords level offset)[i.val]'(by rw [compareLayerWords_length]; exact i.isLt) =
      compareCandidate level offset i.val := by
  simp [compareLayerWords]

theorem crossLayerWords_at
    (level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (crossLayerWords level offset)[i.val]'(by rw [crossLayerWords_length]; exact i.isLt) =
      crossCandidate level offset i.val := by
  simp [crossLayerWords]

def keepPair (K : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < K ∧ p.2 < K)

/-- The value prefix produced after `i` iterations of a layer. -/
def keptComparePrefix
    (K level offset i : ℕ) :
    List (ℕ × ℕ) :=
  ((compareLayerWords level offset).take i).filter
    (keepPair K)

def keptCrossPrefix
    (K level offset i : ℕ) :
    List (ℕ × ℕ) :=
  ((crossLayerWords level offset).take i).filter
    (keepPair K)

theorem keptComparePrefix_finish
    (K level offset : ℕ) :
    keptComparePrefix K level offset
        (2 ^ level) =
      (taskPairs (.compare level offset)).filter
        (keepPair K) := by
  unfold keptComparePrefix
  rw [List.take_of_length_le (le_of_eq (compareLayerWords_length level offset)), compareLayerWords_eq_task]

theorem keptCrossPrefix_finish
    (K level offset : ℕ) :
    keptCrossPrefix K level offset
        (2 ^ level) =
      (taskPairs (.cross level offset)).filter
        (keepPair K) := by
  unfold keptCrossPrefix
  rw [List.take_of_length_le (le_of_eq (crossLayerWords_length level offset)), crossLayerWords_eq_task]

/-- Restricting a list after one more candidate either leaves the
accepted prefix unchanged or appends that candidate. -/
theorem filter_take_succ
    {α : Type*} (xs : List α) (keep : α → Bool)
    (i : ℕ) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter keep) =
      (xs.take i).filter keep ++
        (if keep xs[i] then [xs[i]] else []) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append]
  by_cases key : keep xs[i] = true <;> simp [key]

theorem keptComparePrefix_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    keptComparePrefix K level offset
        (i.val + 1) =
      keptComparePrefix K level offset i.val ++
        (if keepPair K
            (compareCandidate level offset i.val)
         then [compareCandidate level offset i.val]
         else []) := by
  unfold keptComparePrefix
  rw [filter_take_succ]
  · rw [compareLayerWords_at]
  · simpa [compareLayerWords_length]
      using i.isLt

theorem keptCrossPrefix_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    keptCrossPrefix K level offset
        (i.val + 1) =
      keptCrossPrefix K level offset i.val ++
        (if keepPair K
            (crossCandidate level offset i.val)
         then [crossCandidate level offset i.val]
         else []) := by
  unfold keptCrossPrefix
  rw [filter_take_succ]
  · rw [crossLayerWords_at]
  · simpa [crossLayerWords_length]
      using i.isLt

/-- Both numeric schedule columns advance together on an accepted
candidate and stay put on a rejected candidate. -/
theorem keptCompareLow_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (keptComparePrefix K level offset
        (i.val + 1)).map Prod.fst =
      (keptComparePrefix K level offset
        i.val).map Prod.fst ++
        (if keepPair K
            (compareCandidate level offset i.val)
         then [offset + i.val] else []) := by
  rw [keptComparePrefix_step]
  rw [List.map_append]
  by_cases key : keepPair K (compareCandidate level offset i.val) = true <;> simp only [key, ite_true, ite_false] <;> rfl

theorem keptCompareHigh_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (keptComparePrefix K level offset
        (i.val + 1)).map Prod.snd =
      (keptComparePrefix K level offset
        i.val).map Prod.snd ++
        (if keepPair K
            (compareCandidate level offset i.val)
         then [offset + i.val + 2 ^ level]
         else []) := by
  rw [keptComparePrefix_step]
  rw [List.map_append]
  by_cases key : keepPair K (compareCandidate level offset i.val) = true <;> simp only [key, ite_true, ite_false] <;> rfl

theorem keptCrossLow_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (keptCrossPrefix K level offset
        (i.val + 1)).map Prod.fst =
      (keptCrossPrefix K level offset
        i.val).map Prod.fst ++
        (if keepPair K
            (crossCandidate level offset i.val)
         then [offset + i.val] else []) := by
  rw [keptCrossPrefix_step]
  rw [List.map_append]
  by_cases key : keepPair K (crossCandidate level offset i.val) = true <;> simp only [key, ite_true, ite_false] <;> rfl

theorem keptCrossHigh_step
    (K level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (keptCrossPrefix K level offset
        (i.val + 1)).map Prod.snd =
      (keptCrossPrefix K level offset
        i.val).map Prod.snd ++
        (if keepPair K
            (crossCandidate level offset i.val)
         then [offset +
           (2 * 2 ^ level - 1 - i.val)]
         else []) := by
  rw [keptCrossPrefix_step]
  rw [List.map_append]
  by_cases key : keepPair K (crossCandidate level offset i.val) = true <;> simp only [key, ite_true, ite_false] <;> rfl

/-- If candidate `i` survives a filter, it is precisely the next
entry after the filtered prefix before `i`. This is the index fact
 needed to justify the physical store even when later candidates are
 discarded. -/
theorem filter_take_kept_next
    {α : Type*} (xs : List α) (keep : α → Bool)
    (i : ℕ) (hi : i < xs.length)
    (hkeep : keep xs[i] = true) :
    let cursor := ((xs.take i).filter keep).length
    ∃ hcursor : cursor < (xs.filter keep).length,
      (xs.filter keep)[cursor] = xs[i] := by
  dsimp
  have hdecomp :
      xs.filter keep =
        (xs.take i).filter keep ++
          [xs[i]] ++
          (xs.drop (i + 1)).filter keep := by
    calc
      xs.filter keep =
          ((xs.take (i + 1)) ++
            xs.drop (i + 1)).filter keep := by
        rw [List.take_append_drop]
      _ =
          (xs.take (i + 1)).filter keep ++
            (xs.drop (i + 1)).filter keep := by
        rw [List.filter_append]
      _ =
          (xs.take i).filter keep ++
            [xs[i]] ++
            (xs.drop (i + 1)).filter keep := by
        rw [filter_take_succ xs keep i hi]
        simp [hkeep, List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [hdecomp]
    simp
  · simp [hdecomp]

/-- The same next-entry fact within a larger ordered schedule.
`prior` is the output of completed tasks and `later` is the output of
pending tasks. -/
theorem filter_take_kept_next_in_context
    {α : Type*}
    (prior xs later : List α) (keep : α → Bool)
    (i : ℕ) (hi : i < xs.length)
    (hkeep : keep xs[i] = true) :
    let target := prior ++ xs.filter keep ++ later
    let cursor :=
      prior.length + ((xs.take i).filter keep).length
    ∃ hcursor : cursor < target.length,
      target[cursor] = xs[i] := by
  dsimp
  obtain ⟨hlocal, hlocalAt⟩ :=
    filter_take_kept_next xs keep i hi hkeep
  have hcursor :
      prior.length +
          ((xs.take i).filter keep).length <
        (prior ++ xs.filter keep ++ later).length := by
    simp only [List.length_append]
    omega
  refine ⟨hcursor, ?_⟩
  simpa [List.getElem_append_right,
    List.getElem_append_left, hlocal,
    Nat.add_sub_cancel_left]
    using hlocalAt

/-- Unified numeric view of the two physical layer tags. -/
def layerWords (tag level offset : ℕ) :
    List (ℕ × ℕ) :=
  if tag = 2 then compareLayerWords level offset
  else crossLayerWords level offset

def layerCandidate (tag level offset i : ℕ) :
    ℕ × ℕ :=
  if tag = 2 then compareCandidate level offset i
  else crossCandidate level offset i

theorem layerWords_length
    (tag level offset : ℕ) :
    (layerWords tag level offset).length =
      2 ^ level := by
  by_cases h : tag = 2 <;>
    simp [layerWords, h,
      compareLayerWords_length,
      crossLayerWords_length]

theorem layerWords_at
    (tag level offset : ℕ)
    (i : Fin (2 ^ level)) :
    (layerWords tag level offset)[i.val]'(by rw [layerWords_length]; exact i.isLt) =
      layerCandidate tag level offset i.val := by
  by_cases h : tag = 2
  · simpa [layerWords, layerCandidate, h]
      using compareLayerWords_at level offset i
  · simpa [layerWords, layerCandidate, h]
      using crossLayerWords_at level offset i

end StrongSpernerBitonicLayerWords
end FairDivision.FE.Hardness
