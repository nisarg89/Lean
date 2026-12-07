import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerAlignment
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# One physically costed, schedule-aligned layer iteration

This combines the bounded RAM step with the exact full-list alignment
lemma. The resulting prefix invariant treats accepted and discarded
comparator candidates separately.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerAlignedStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix
open StrongSpernerBitonicLayerWords
open StrongSpernerBitonicLayerStepRAM
open StrongSpernerBitonicLayerAlignment
open StrongSpernerBitonicRestrictedPairRAM

theorem emitLayerBody_aligned
    (B K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ))
    (i : Fin (2 ^ level))
    (σ : Env)
    (hTag : σ.vars "schedule.tag" = tag)
    (hTagValue : tag = 2 ∨ tag = 3)
    (hHalf : σ.vars "schedule.half" =
      2 ^ level)
    (hOffset : σ.vars "schedule.offset" = offset)
    (hI : σ.vars "schedule.i" = i.val)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hCursor : σ.vars "schedule.out" =
      cursorBefore K tag level offset
        i.val prior)
    (hLowPrefix : PrefixFilled
      (targetLow K tag level offset
        prior later)
      (σ.arrs "sorter.schedule.low")
      (cursorBefore K tag level offset
        i.val prior))
    (hHighPrefix : PrefixFilled
      (targetHigh K tag level offset
        prior later)
      (σ.arrs "sorter.schedule.high")
      (cursorBefore K tag level offset
        i.val prior))
    (hTagB : tag < B)
    (hHalfB : 2 ^ level < B)
    (hOffsetB : offset < B)
    (hKB : K < B)
    (hTargetB :
      (targetPairs K tag level offset
        prior later).length + 1 < B)
    (hLowB : offset + i.val < B)
    (hCompareB :
      offset + i.val + 2 ^ level < B)
    (hDoubleB : 2 * 2 ^ level < B)
    (hCrossB :
      offset +
        (2 * 2 ^ level - 1 - i.val) < B) :
    ∃ τ, Run B StrongSpernerBitonicStackRAM.emitLayerBody σ τ 40 ∧
      τ.vars "schedule.i" = i.val + 1 ∧
      τ.vars "schedule.out" =
        cursorBefore K tag level offset
          (i.val + 1) prior ∧
      PrefixFilled
        (targetLow K tag level offset
          prior later)
        (τ.arrs "sorter.schedule.low")
        (cursorBefore K tag level offset
          (i.val + 1) prior) ∧
      PrefixFilled
        (targetHigh K tag level offset
          prior later)
        (τ.arrs "sorter.schedule.high")
        (cursorBefore K tag level offset
          (i.val + 1) prior) := by
  let cursor := cursorBefore K tag level
    offset i.val prior
  let low := offset + i.val
  let high := layerHigh tag (2 ^ level)
    offset i.val
  have hCandidate :
      layerCandidate tag level offset i.val =
        (low, high) := by
    simpa [low, high] using
      layerCandidate_eq_physical
        tag level offset i.val
  have hCursorNextB : cursor + 1 < B := by
    have hcurLe := hLowPrefix.2.1
    have hlen :=
      (target_column_lengths K tag level
        offset prior later).1
    dsimp [cursor] at *
    omega
  have hLowLength : low < K → high < K →
      cursor <
        (σ.arrs "sorter.schedule.low").length := by
    intro hlo hhi
    have hAccept :
        (layerCandidate tag level offset
          i.val).1 < K ∧
        (layerCandidate tag level offset
          i.val).2 < K := by
      simpa [hCandidate] using
        (And.intro hlo hhi)
    obtain ⟨hIdx, _, _, _⟩ :=
      accepted_candidate_at_cursor
        K tag level offset prior later
        i hAccept
    have hlen := hLowPrefix.1
    dsimp [cursor] at *
    omega
  have hHighLength : low < K → high < K →
      cursor <
        (σ.arrs "sorter.schedule.high").length := by
    intro hlo hhi
    have hAccept :
        (layerCandidate tag level offset
          i.val).1 < K ∧
        (layerCandidate tag level offset
          i.val).2 < K := by
      simpa [hCandidate] using
        (And.intro hlo hhi)
    obtain ⟨_, hIdx, _, _⟩ :=
      accepted_candidate_at_cursor
        K tag level offset prior later
        i hAccept
    have hlen := hHighPrefix.1
    dsimp [cursor] at *
    omega
  have hIB : i.val + 1 < B := by
    have hi := i.isLt
    omega
  have hHighB : high < B := by
    simp [high, layerHigh]
    split_ifs <;> assumption
  let τ := layerStepState σ K cursor
    tag (2 ^ level) offset i.val
  have rStep : Run B StrongSpernerBitonicStackRAM.emitLayerBody σ τ 40 :=
    emitLayerBody_run B K cursor tag
      (2 ^ level) offset i.val σ
      hTag hTagValue hHalf hOffset hI hK
      hCursor hIB hTagB hHalfB
      hOffsetB hKB hCursorNextB
      hLowB hCompareB hDoubleB hCrossB
      hLowLength hHighLength
  have hNext :=
    cursorBefore_step K tag level offset
      prior i
  have hKeepEq :
      keepPair K
        (layerCandidate tag level offset
          i.val) =
        decide (low < K ∧ high < K) := by
    simp [keepPair, hCandidate]
  by_cases hAccept : low < K ∧ high < K
  · obtain ⟨hLowIdx, hHighIdx,
      hLowAt, hHighAt⟩ :=
      accepted_candidate_at_cursor
        K tag level offset prior later
        i (by simpa [hCandidate] using
          hAccept)
    let σ₂ :=
      (σ.setVar "schedule.low" low).setVar
        "schedule.high" high
    have hLowPrefix₂ : PrefixFilled
        (targetLow K tag level offset
          prior later)
        (σ₂.arrs "sorter.schedule.low")
        cursor := by
      simpa [σ₂, cursor] using
        hLowPrefix
    have hHighPrefix₂ : PrefixFilled
        (targetHigh K tag level offset
          prior later)
        (σ₂.arrs "sorter.schedule.high")
        cursor := by
      simpa [σ₂, cursor] using
        hHighPrefix
    have hStored :=
      storedPairState_prefix_accept
        σ₂ K cursor low high
        (targetLow K tag level offset
          prior later)
        (targetHigh K tag level offset
          prior later)
        hAccept hLowPrefix₂
        hHighPrefix₂ hLowIdx hHighIdx
        (by simpa [hCandidate] using
          hLowAt)
        (by simpa [hCandidate] using
          hHighAt)
    have hNextCursor :
        cursorBefore K tag level offset
          (i.val + 1) prior = cursor + 1 := by
      rw [hNext, hKeepEq]
      simp [hAccept, cursor]
    refine ⟨τ, rStep, ?_, ?_, ?_, ?_⟩
    · simp [τ, layerStepState]
    · simp [τ, layerStepState,
        storedPairState, hAccept,
        hNextCursor, cursor, hCursor,
        σ₂, low, high]
    · simpa [τ, layerStepState,
        σ₂, hNextCursor, low, high]
        using hStored.1
    · simpa [τ, layerStepState,
        σ₂, hNextCursor, low, high]
        using hStored.2
  · have hNextCursor :
        cursorBefore K tag level offset
          (i.val + 1) prior = cursor := by
      rw [hNext, hKeepEq]
      simp [hAccept, cursor]
    let σ₂ :=
      (σ.setVar "schedule.low" low).setVar
        "schedule.high" high
    have hRejected :
        storedPairState σ₂ K cursor
          low high = σ₂ :=
      storedPairState_reject
        σ₂ K cursor low high hAccept
    refine ⟨τ, rStep, ?_, ?_, ?_, ?_⟩
    · simp [τ, layerStepState]
    · simp [τ, layerStepState,
        hRejected, hNextCursor,
        σ₂, cursor, hCursor,
        low, high]
    · simpa [τ, layerStepState,
        hRejected, hNextCursor,
        σ₂, cursor, low, high]
        using hLowPrefix
    · simpa [τ, layerStepState,
        hRejected, hNextCursor,
        σ₂, cursor, low, high]
        using hHighPrefix

end StrongSpernerBitonicLayerAlignedStepRAM
end FairDivision.FE.Hardness
