import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerAlignedStepRAM
import Mathlib.Tactic

/-!
# Complete counted physical comparator-layer loop

The layer loop visits each candidate pair once in increasing local
index. Its invariant carries the exact prefix of both full schedule
columns and the filtered output cursor. This file supplies the costed
loop required by the stack dispatcher.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicLayerWords
open StrongSpernerBitonicLayerAlignment
open StrongSpernerBitonicLayerAlignedStepRAM

def LayerInvariant
    (K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ))
    (ρ : Env) : Prop :=
  ∃ i, i ≤ 2 ^ level ∧
    ρ.vars "schedule.i" = i ∧
    ρ.vars "schedule.out" =
      cursorBefore K tag level offset
        i prior ∧
    ρ.vars "schedule.tag" = tag ∧
    ρ.vars "schedule.half" =
      2 ^ level ∧
    ρ.vars "schedule.offset" = offset ∧
    ρ.vars "sorter.copy.limit" = K ∧
    PrefixFilled
      (targetLow K tag level offset
        prior later)
      (ρ.arrs "sorter.schedule.low")
      (cursorBefore K tag level offset
        i prior) ∧
    PrefixFilled
      (targetHigh K tag level offset
        prior later)
      (ρ.arrs "sorter.schedule.high")
      (cursorBefore K tag level offset
        i prior)

theorem emitLayer_spec
    (B K tag level offset : ℕ)
    (prior later : List (ℕ × ℕ))
    (hTagValue : tag = 2 ∨ tag = 3)
    (hTagB : tag < B)
    (hHalfB : 2 ^ level < B)
    (hOffsetB : offset < B)
    (hKB : K < B)
    (hTargetB :
      (targetPairs K tag level offset
        prior later).length + 1 < B)
    (hBounds : ∀ i : Fin (2 ^ level),
      offset + i.val < B ∧
      offset + i.val + 2 ^ level < B ∧
      2 * 2 ^ level < B ∧
      offset +
        (2 * 2 ^ level - 1 - i.val) < B) :
    Spec B
      (fun σ =>
        σ.vars "schedule.tag" = tag ∧
        σ.vars "schedule.half" =
          2 ^ level ∧
        σ.vars "schedule.offset" = offset ∧
        σ.vars "sorter.copy.limit" = K ∧
        σ.vars "schedule.out" =
          prior.length ∧
        PrefixFilled
          (targetLow K tag level offset
            prior later)
          (σ.arrs "sorter.schedule.low")
          prior.length ∧
        PrefixFilled
          (targetHigh K tag level offset
            prior later)
          (σ.arrs "sorter.schedule.high")
          prior.length)
      emitLayer
      (fun _ τ =>
        τ.vars "schedule.i" =
          2 ^ level ∧
        τ.vars "schedule.out" =
          cursorBefore K tag level offset
            (2 ^ level) prior ∧
        PrefixFilled
          (targetLow K tag level offset
            prior later)
          (τ.arrs "sorter.schedule.low")
          (cursorBefore K tag level offset
            (2 ^ level) prior) ∧
        PrefixFilled
          (targetHigh K tag level offset
            prior later)
          (τ.arrs "sorter.schedule.high")
          (cursorBefore K tag level offset
            (2 ^ level) prior))
      ((40 + 4) * 2 ^ level + 6) := by
  intro σ ⟨hTagσ, hHalfσ,
    hOffsetσ, hKσ, hOutσ,
    hLowσ, hHighσ⟩
  let I := LayerInvariant K tag level
    offset prior later
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "schedule.i" <
          2 ^ level)
      emitLayerBody
      (fun ρ θ => I θ ∧
        θ.vars "schedule.i" =
          ρ.vars "schedule.i" + 1)
      40 := by
    intro ρ ⟨⟨i, hiLe,
      hIρ, hOutρ, hTagρ,
      hHalfρ, hOffsetρ, hKρ,
      hLowρ, hHighρ⟩, hlt⟩
    let index : Fin (2 ^ level) :=
      ⟨i, by simpa [hIρ] using hlt⟩
    obtain ⟨hLowB, hCompareB,
      hDoubleB, hCrossB⟩ :=
      hBounds index
    obtain ⟨θ, rStep, hIθ,
      hOutθ, hLowθ, hHighθ⟩ :=
      emitLayerBody_aligned
        B K tag level offset prior later
        index ρ hTagρ hTagValue hHalfρ
        hOffsetρ hIρ hKρ hOutρ
        hLowρ hHighρ hTagB hHalfB
        hOffsetB hKB hTargetB
        hLowB hCompareB hDoubleB
        hCrossB
    have hTagθ :
        θ.vars "schedule.tag" = tag := by
      rw [rStep.frame_var
        "schedule.tag" (by decide)]
      exact hTagρ
    have hHalfθ :
        θ.vars "schedule.half" =
          2 ^ level := by
      rw [rStep.frame_var
        "schedule.half" (by decide)]
      exact hHalfρ
    have hOffsetθ :
        θ.vars "schedule.offset" =
          offset := by
      rw [rStep.frame_var
        "schedule.offset" (by decide)]
      exact hOffsetρ
    have hKθ :
        θ.vars "sorter.copy.limit" = K := by
      rw [rStep.frame_var
        "sorter.copy.limit" (by decide)]
      exact hKρ
    refine ⟨θ, rStep,
      ⟨i + 1, by omega,
        hIθ, hOutθ, hTagθ,
        hHalfθ, hOffsetθ, hKθ,
        hLowθ, hHighθ⟩,
      ?_⟩
    simpa [hIρ] using hIθ
  have hle : ∀ ρ, I ρ →
      ρ.vars "schedule.i" ≤
        2 ^ level := by
    intro ρ ⟨i, hi, hIρ, _⟩
    simpa [hIρ] using hi
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "schedule.half" =
        2 ^ level := by
    intro ρ ⟨i, hi, hIρ,
      hOutρ, hTagρ, hHalfρ, _⟩
    exact hHalfρ
  have hloop :=
    Spec.forRangeZero
      "schedule.i" "schedule.half"
      I (2 ^ level) 40
      hHalfB hle hlimit hstep
  have hpre :
      I (σ.setVar "schedule.i" 0) := by
    refine ⟨0, by omega,
      by simp, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · simpa [cursorBefore] using hOutσ
    · simpa using hTagσ
    · simpa using hHalfσ
    · simpa using hOffsetσ
    · simpa using hKσ
    · simpa [cursorBefore] using hLowσ
    · simpa [cursorBefore] using hHighσ
  obtain ⟨τ, rLoop,
    ⟨i, hiLe, hIτ, hOutτ,
      hTagτ, hHalfτ, hOffsetτ,
      hKτ, hLowτ, hHighτ⟩,
    hFull⟩ := hloop σ hpre
  have hiEq : i = 2 ^ level := by
    omega
  refine ⟨τ,
    by simpa [emitLayer] using rLoop,
    ?_, ?_, ?_, ?_⟩
  · exact hFull
  · simpa [hiEq] using hOutτ
  · simpa [hiEq] using hLowτ
  · simpa [hiEq] using hHighτ

end StrongSpernerBitonicLayerLoopRAM
end FairDivision.FE.Hardness
