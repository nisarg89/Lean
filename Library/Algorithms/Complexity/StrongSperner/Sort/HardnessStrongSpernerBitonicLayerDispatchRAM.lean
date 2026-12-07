import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicZeroDispatchRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerLoopRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskBounds
import Mathlib.Tactic

/-!
# Physical dispatch of a compare or cross layer task

The fixed dispatcher computes the layer half-width, then invokes the
counted physical layer loop. It preserves the separate task-stack
arrays while extending the two schedule-column prefixes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerDispatchRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicStackState
open StrongSpernerBitonicTaskBounds
open StrongSpernerBitonicLayerAlignment
open StrongSpernerBitonicLayerLoopRAM

theorem processLayerTask_run
    (B capacity K tag level offset power : ℕ)
    (prior later : List (ℕ × ℕ))
    (pending : List
      StrongSpernerBitonicTaskExpansion.Task)
    (σ : Env)
    (hStack : StackArrays pending capacity σ)
    (hTagValue : tag = 2 ∨ tag = 3)
    (hTag : σ.vars "schedule.tag" = tag)
    (hLevel : σ.vars "schedule.level" = level)
    (hOffset : σ.vars "schedule.offset" = offset)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hOut : σ.vars "schedule.out" = prior.length)
    (hLowPrefix : PrefixFilled
      (targetLow K tag level offset
        prior later)
      (σ.arrs "sorter.schedule.low")
      prior.length)
    (hHighPrefix : PrefixFilled
      (targetHigh K tag level offset
        prior later)
      (σ.arrs "sorter.schedule.high")
      prior.length)
    (hB : 3 < B)
    (hKB : K < B)
    (hWithin : offset +
      2 ^ (level + 1) ≤ power)
    (hPowerB : power < B)
    (hTargetB :
      (targetPairs K tag level offset
        prior later).length + 1 < B) :
    ∃ τ, Run B processTask σ τ
        (44 * 2 ^ level + 14) ∧
      StackArrays pending capacity τ ∧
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
          (2 ^ level) prior) := by
  have hTagB : tag < B := by
    rcases hTagValue with rfl | rfl <;>
      omega
  have hLevelB : level < B := by
    have hp : 2 ^ level < B := by
      have hpow : 0 < 2 ^ level :=
        pow_pos (by decide : 0 < 2) _
      simp only [Nat.pow_succ] at hWithin
      omega
    have hLevelLePow : level ≤ 2 ^ level := by
      exact (Nat.lt_two_pow_self (n := level)).le
    omega
  have hHalfB : 2 ^ level < B := by
    simp only [Nat.pow_succ] at hWithin
    have hp : 0 < 2 ^ level :=
      pow_pos (by decide : 0 < 2) _
    omega
  have eTag :
      (Expr.var "schedule.tag").evalB B σ =
        some tag := by
    simpa [hTag] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.tag")
        (by simpa [hTag] using hTagB))
  have eTwo :
      (Expr.lit 2).evalB B σ =
        some 2 := evalB_lit (by omega)
  have cOuter :
      (Cond.lt (.var "schedule.tag")
        (.lit 2)).evalB B σ =
          some false := by
    have hlt : ¬ tag < 2 := by
      rcases hTagValue with rfl | rfl <;>
        omega
    simpa [hlt] using
      evalB_condLt eTag eTwo
  have eOne :
      (Expr.lit 1).evalB B σ =
        some 1 := evalB_lit (by omega)
  have eLevel :
      (Expr.var "schedule.level").evalB B σ =
        some level := by
    simpa [hLevel] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.level")
        (by simpa [hLevel] using
          hLevelB))
  have eHalf :
      (Expr.shiftl (.lit 1)
        (.var "schedule.level")).evalB B σ =
          some (2 ^ level) := by
    simpa only [Bop.apply_shiftl,
      one_mul] using
      (evalB_bin (op := .shiftl) eOne eLevel
        (by simpa only [Bop.apply_shiftl, one_mul]
          using hHalfB))
  let υ := σ.setVar
    "schedule.half" (2 ^ level)
  have rHalf : Run B
      (.assign "schedule.half"
        (.shiftl (.lit 1)
          (.var "schedule.level")))
      σ υ 4 := by
    simpa [υ, Expr.size] using
      (Run.assign eHalf)
  have hBounds : ∀ i : Fin (2 ^ level),
      offset + i.val < B ∧
      offset + i.val + 2 ^ level < B ∧
      2 * 2 ^ level < B ∧
      offset +
        (2 * 2 ^ level - 1 - i.val) < B :=
    layer_bounds B power level offset
      hWithin hPowerB
  obtain ⟨τ, rLayer, hIτ,
    hOutτ, hLowτ, hHighτ⟩ :=
    (emitLayer_spec B K tag level offset
      prior later hTagValue hTagB hHalfB
      ((Nat.le_add_right offset _).trans_lt (hWithin.trans_lt hPowerB)) hKB hTargetB hBounds)
      υ ⟨by simpa [υ] using hTag,
        by simp [υ],
        by simpa [υ] using hOffset,
        by simpa [υ] using hK,
        by simpa [υ] using hOut,
        by simpa [υ] using hLowPrefix,
        by simpa [υ] using hHighPrefix⟩
  have hStackτ : StackArrays pending
      capacity τ := by
    rcases hStack with
      ⟨hSp, hTagArr,
        hLevelArr, hOffsetArr⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rLayer.frame_var
        "schedule.sp" (by decide)]
      simpa [υ] using hSp
    · rw [rLayer.frame_arr
        "schedule.stack.tag" (by decide)]
      simpa [υ] using hTagArr
    · rw [rLayer.frame_arr
        "schedule.stack.level" (by decide)]
      simpa [υ] using hLevelArr
    · rw [rLayer.frame_arr
        "schedule.stack.offset" (by decide)]
      simpa [υ] using hOffsetArr
  have rAll : Run B processTask σ τ
      (44 * 2 ^ level + 14) := by
    have rBody := rHalf.seq rLayer
    unfold processTask
    apply (Run.ite_false cOuter rBody).mono
    simp [Cond.size,Expr.size]
    omega
  exact ⟨τ, rAll, hStackτ,
    hOutτ, hLowτ, hHighτ⟩

end StrongSpernerBitonicLayerDispatchRAM
end FairDivision.FE.Hardness
