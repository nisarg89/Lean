import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLevelRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicScheduleInvariant
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackState
import Mathlib.Tactic

/-!
# Physical initialization of the bitonic schedule generator

The fixed setup computes the covering power, zeros both cursors, and
pushes the root sort task. The resulting arrays and scalars satisfy
the global task/output invariant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicScheduleSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackPushRAM
open StrongSpernerBitonicStackState
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicLevelRAM
open StrongSpernerBitonicScheduleInvariant
open StrongSpernerSorterScheduleWords

theorem scheduleSetup_run
    (B K : ℕ) (σ : Env)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hB : 3 < B)
    (hKB : K < B)
    (hLevelB : Nat.clog 2 K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB :
      sortNodes (Nat.clog 2 K) < B)
    (hStackTagLength :
      (σ.arrs "schedule.stack.tag").length =
        sortNodes (Nat.clog 2 K))
    (hStackLevelLength :
      (σ.arrs "schedule.stack.level").length =
        sortNodes (Nat.clog 2 K))
    (hStackOffsetLength :
      (σ.arrs "schedule.stack.offset").length =
        sortNodes (Nat.clog 2 K))
    (hLowLength :
      (σ.arrs "sorter.schedule.low").length =
        (lowWords K).length)
    (hHighLength :
      (σ.arrs "sorter.schedule.high").length =
        (highWords K).length) :
    ∃ τ, Run B scheduleSetup σ τ
        (12 * Nat.clog 2 K + 25) ∧
      ScheduleInvariant K τ := by
  let k := Nat.clog 2 K
  let capacity := sortNodes k
  obtain ⟨ρ, rLevel, hLevelρ,
    hPowerρ, hKρ⟩ :=
    findScheduleLevel_spec B K σ
      hK hKB hLevelB hPowerB
  let ρ₀ := ρ.setVar "schedule.sp" 0
  have rSp : Run B
      (.assign "schedule.sp" (.lit 0))
      ρ ρ₀ 2 := by
    simpa [ρ₀, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  let ρ₁ := ρ₀.setVar
    "schedule.out" 0
  have rOut : Run B
      (.assign "schedule.out" (.lit 0))
      ρ₀ ρ₁ 2 := by
    simpa [ρ₁, Expr.size] using
      (Run.assign
        (evalB_lit (by omega : 0 < B)))
  have hTagLenρ :
      (ρ.arrs "schedule.stack.tag").length =
        capacity := by
    rw [rLevel.frame_arr
      "schedule.stack.tag" (by decide)]
    simpa [capacity, k] using
      hStackTagLength
  have hLevelLenρ :
      (ρ.arrs "schedule.stack.level").length =
        capacity := by
    rw [rLevel.frame_arr
      "schedule.stack.level" (by decide)]
    simpa [capacity, k] using
      hStackLevelLength
  have hOffsetLenρ :
      (ρ.arrs "schedule.stack.offset").length =
        capacity := by
    rw [rLevel.frame_arr
      "schedule.stack.offset" (by decide)]
    simpa [capacity, k] using
      hStackOffsetLength
  have hStack₁ : StackArrays []
      capacity ρ₁ := by
    apply initial_stackArrays capacity ρ₁
    · simp [ρ₁, ρ₀]
    · simpa [ρ₁, ρ₀] using hTagLenρ
    · simpa [ρ₁, ρ₀] using hLevelLenρ
    · simpa [ρ₁, ρ₀] using
        hOffsetLenρ
  let root := Task.sort k 0
  have eTag :
      (Expr.lit 0).evalB B ρ₁ =
        some (taskTag root) := by
    simpa [root, taskTag] using
      (evalB_lit (σ := ρ₁) (by omega : 0 < B))
  have hLevel₁ :
      ρ₁.vars "schedule.level" = k := by
    simpa [ρ₁, ρ₀, k] using
      hLevelρ
  have eLevel :
      (Expr.var "schedule.level").evalB B ρ₁ =
        some (taskLevel root) := by
    simpa [root, taskLevel, hLevel₁]
      using (evalB_var (B := B) (σ := ρ₁)
        (x := "schedule.level")
        (by simpa [hLevel₁, k]
          using hLevelB))
  have eOffset :
      (Expr.lit 0).evalB B ρ₁ =
        some (taskOffset root) := by
    simpa [root, taskOffset] using
      (evalB_lit (σ := ρ₁) (by omega : 0 < B))
  have hSlot : 0 < capacity := by
    have hp := taskNodes_pos root
    simpa [root, taskNodes, capacity]
      using hp
  let τ := pushedState ρ₁ 0
    (taskTag root) (taskLevel root)
    (taskOffset root)
  have hPush :=
    pushTask_stack_run B capacity
      [] root (.lit 0)
      (.var "schedule.level")
      (.lit 0) ρ₁ hStack₁
      (by simpa using hSlot)
      (by change 1 < B; omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eTag eLevel eOffset
  have rPush : Run B
      (pushTask (.lit 0)
        (.var "schedule.level")
        (.lit 0)) ρ₁ τ 13 := by
    simpa [τ, root, Expr.size]
      using hPush.1
  have hStackτ : StackArrays
      [root] capacity τ := by
    simpa [τ] using hPush.2
  have rAll : Run B scheduleSetup σ τ
      (12 * k + 25) := by
    have r := rLevel.seq
      (rSp.seq (rOut.seq rPush))
    simpa [scheduleSetup, k,
      Nat.add_assoc] using r.mono (by omega)
  have hLowLenτ :
      (τ.arrs "sorter.schedule.low").length =
        (lowWords K).length := by
    rw [rAll.frame_arr
      "sorter.schedule.low" (by decide)]
    exact hLowLength
  have hHighLenτ :
      (τ.arrs "sorter.schedule.high").length =
        (highWords K).length := by
    rw [rAll.frame_arr
      "sorter.schedule.high" (by decide)]
    exact hHighLength
  have hKτ :
      τ.vars "sorter.copy.limit" = K := by
    simpa [τ, pushedState,
      ρ₁, ρ₀] using hKρ
  have hPowerτ :
      τ.vars "schedule.power" =
        2 ^ k := by
    simpa [τ, pushedState,
      ρ₁, ρ₀, k] using hPowerρ
  have hOutτ :
      τ.vars "schedule.out" = 0 := by
    simp [τ, pushedState, ρ₁]
  have hIτ : ScheduleInvariant K τ := by
    exact initial_schedule_invariant K τ
      (by simpa [root, capacity, k]
        using hStackτ)
      hKτ (by simpa [k] using hPowerτ)
      hOutτ hLowLenτ hHighLenτ
  exact ⟨τ,
    by simpa [k] using rAll,
    hIτ⟩

end StrongSpernerBitonicScheduleSetupRAM
end FairDivision.FE.Hardness
