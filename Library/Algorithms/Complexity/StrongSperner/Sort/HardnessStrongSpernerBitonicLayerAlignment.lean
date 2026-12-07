import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerStepRAM
import Mathlib.Tactic

/-!
# Exact full-schedule column alignment at one physical layer cursor

`prior` consists of completed task output, `later` of pending-task
output. The current layer is visited in order. An accepted candidate
occupies the next cell in both complete schedule columns; a rejected
candidate consumes no cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerAlignment

open StrongSpernerBitonicLayerWords
open StrongSpernerBitonicLayerStepRAM

def targetPairs (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  prior ++
    (layerWords tag level offset).filter
      (keepPair K) ++ later

def targetLow (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ)) :
    List ℕ :=
  (targetPairs K tag level offset prior later).map
    Prod.fst

def targetHigh (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ)) :
    List ℕ :=
  (targetPairs K tag level offset prior later).map
    Prod.snd

def cursorBefore (K tag level offset i : ℕ)
    (prior : List (ℕ × ℕ)) : ℕ :=
  prior.length +
    (((layerWords tag level offset).take i).filter
      (keepPair K)).length

theorem target_column_lengths
    (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ)) :
    (targetLow K tag level offset prior later).length =
        (targetPairs K tag level offset prior later).length ∧
      (targetHigh K tag level offset prior later).length =
        (targetPairs K tag level offset prior later).length := by
  simp [targetLow, targetHigh]

/-- Both columns have an in-range next cell when the physical
restriction guard accepts the candidate. -/
theorem accepted_candidate_at_cursor
    (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ))
    (i : Fin (2 ^ level))
    (hAccept :
      (layerCandidate tag level offset i.val).1 < K ∧
      (layerCandidate tag level offset i.val).2 < K) :
    let cursor := cursorBefore K tag level offset
      i.val prior
    ∃ (hLow : cursor <
          (targetLow K tag level offset
            prior later).length)
      (hHigh : cursor <
          (targetHigh K tag level offset
            prior later).length),
      (targetLow K tag level offset
        prior later)[cursor] =
          (layerCandidate tag level offset i.val).1 ∧
      (targetHigh K tag level offset
        prior later)[cursor] =
          (layerCandidate tag level offset i.val).2 := by
  dsimp [cursorBefore]
  have hi :
      i.val <
        (layerWords tag level offset).length := by
    simpa [layerWords_length] using i.isLt
  have hKeep :
      keepPair K
        ((layerWords tag level offset)[i.val]) =
          true := by
    rw [layerWords_at tag level offset i]
    simp [keepPair, hAccept]
  obtain ⟨hPairIndex, hPairAt⟩ :=
    filter_take_kept_next_in_context
      prior (layerWords tag level offset)
      later (keepPair K) i.val hi hKeep
  have hLowIndex :
      prior.length +
          (((layerWords tag level offset).take
              i.val).filter (keepPair K)).length <
        (targetLow K tag level offset
          prior later).length := by
    simpa [targetLow, targetPairs] using
      hPairIndex
  have hHighIndex :
      prior.length +
          (((layerWords tag level offset).take
              i.val).filter (keepPair K)).length <
        (targetHigh K tag level offset
          prior later).length := by
    simpa [targetHigh, targetPairs] using
      hPairIndex
  refine ⟨hLowIndex, hHighIndex,
    ?_, ?_⟩
  · simpa only [targetLow, targetPairs, List.getElem_map,
      layerWords_at tag level offset i]
      using congrArg Prod.fst hPairAt
  · simpa only [targetHigh, targetPairs, List.getElem_map,
      layerWords_at tag level offset i]
      using congrArg Prod.snd hPairAt

/-- The next cursor depends only on whether this candidate passed the
two-endpoint guard. -/
theorem cursorBefore_step
    (K tag level offset : ℕ)
    (prior : List (ℕ × ℕ))
    (i : Fin (2 ^ level)) :
    cursorBefore K tag level offset
        (i.val + 1) prior =
      cursorBefore K tag level offset
        i.val prior +
        (if keepPair K
            (layerCandidate tag level offset i.val)
         then 1 else 0) := by
  unfold cursorBefore
  have hi :
      i.val <
        (layerWords tag level offset).length := by
    simpa [layerWords_length] using i.isLt
  rw [filter_take_succ
    (layerWords tag level offset)
    (keepPair K) i.val hi]
  rw [layerWords_at tag level offset i]
  cases hkeep : keepPair K
      (layerCandidate tag level offset i.val) <;>
    simp [hkeep, List.length_append, Nat.add_assoc]

end StrongSpernerBitonicLayerAlignment
end FairDivision.FE.Hardness
