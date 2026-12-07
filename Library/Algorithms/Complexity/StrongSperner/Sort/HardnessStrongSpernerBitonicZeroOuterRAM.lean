import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicMergeOuterRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicZeroDispatchRAM
import Mathlib.Tactic

/-!
# One complete outer-loop iteration for a zero-level task

The physical pop followed by the zero-level dispatcher emits no
comparators. This module handles either a sort or a merge leaf. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicZeroOuterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicStackTrace
open StrongSpernerBitonicTaskBounds
open StrongSpernerBitonicTaskPartition
open StrongSpernerBitonicStackState
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackPopRAM
open StrongSpernerBitonicScheduleInvariant
open StrongSpernerBitonicZeroDispatchRAM
open StrongSpernerBitonicLayerWords
open StrongSpernerSorterScheduleWords

/-- The shared physical leaf proof leaves the completed comparator
prefix and all schedule arrays unchanged. -/
theorem zero_outer_step
    (B K : ℕ) (head : Task)
    (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hTag : taskTag head = 0 ∨ taskTag head = 1)
    (hLevel : taskLevel head = 0)
    (hPendingStep : stepPending (head :: tail) = tail)
    (hEmittedStep : stepEmitted (head :: tail) = [])
    (hStack : StackArrays (head :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes (head :: tail) ≤
      sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K) (head :: tail))
    (hPartition : Partition K completed
      (head :: tail))
    (hK : σ.vars "sorter.copy.limit" = K)
    (hPower : σ.vars "schedule.power" =
      2 ^ Nat.clog 2 K)
    (hOut : σ.vars "schedule.out" =
      (completed.filter (keepPair K)).length)
    (hLowPrefix : PrefixFilled (lowWords K)
      (σ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length)
    (hHighPrefix : PrefixFilled (highWords K)
      (σ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length) :
    ∃ τ, Run B
        (.seq StrongSpernerBitonicStackRAM.popTask
          StrongSpernerBitonicStackRAM.processTask)
        σ τ 22 ∧
      ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes (head :: tail) := by
  let capacity := sortNodes (Nat.clog 2 K)
  let power := 2 ^ Nat.clog 2 K
  have hHeadWithin : TaskWithin power head :=
    hWithin head (by simp)
  obtain ⟨hTagB, hLevelB, hOffsetB⟩ :=
    task_fields_bound B power head hB
      (by simpa [power] using hPowerB)
      hHeadWithin
  have hSpB : (head :: tail).length < B :=
    (taskList_length_le_nodes (head :: tail)).trans_lt (hNodes.trans_lt hCapacityB)
  let υ := poppedState σ (head :: tail).length
    (taskTag head) (taskLevel head) (taskOffset head)
  obtain ⟨rPop, hStackυ⟩ :=
    popTask_stack_run B capacity head tail σ
      hStack hSpB hTagB hLevelB hOffsetB
  have hTagυ : υ.vars "schedule.tag" =
      taskTag head := by
    simp [υ, poppedState]
  have hLevelυ : υ.vars "schedule.level" = 0 := by
    simpa [υ, poppedState] using hLevel
  have rProcess : Run B
      StrongSpernerBitonicStackRAM.processTask
      υ υ 9 :=
    processZeroTask_run B (taskTag head) υ
      hTag hTagυ hLevelυ hB
  have rAll : Run B
      (.seq StrongSpernerBitonicStackRAM.popTask
        StrongSpernerBitonicStackRAM.processTask)
      σ υ 22 := by
    simpa using rPop.seq rProcess
  have hNodesTail : taskListNodes tail ≤ capacity := by
    have hdec := stepPending_nodes head tail
    rw [hPendingStep] at hdec
    omega
  have hWithinTail : TasksWithin power tail := by
    intro task ht
    exact hWithin task (by simp [ht])
  have hPartitionTail : Partition K completed tail := by
    have hp := partition_step K completed
      (head :: tail) hPartition
    simpa [hEmittedStep, hPendingStep]
      using hp
  have hKυ : υ.vars "sorter.copy.limit" = K := by
    rw [rAll.frame_var
      "sorter.copy.limit" (by decide)]
    exact hK
  have hPowerυ : υ.vars "schedule.power" = power := by
    rw [rAll.frame_var
      "schedule.power" (by decide)]
    exact hPower
  have hOutυ : υ.vars "schedule.out" =
      (completed.filter (keepPair K)).length := by
    rw [rPop.frame_var
      "schedule.out" (by decide)]
    exact hOut
  have hLowυ : PrefixFilled (lowWords K)
      (υ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length := by
    rw [rPop.frame_arr
      "sorter.schedule.low" (by decide)]
    exact hLowPrefix
  have hHighυ : PrefixFilled (highWords K)
      (υ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length := by
    rw [rPop.frame_arr
      "sorter.schedule.high" (by decide)]
    exact hHighPrefix
  have hIυ : ScheduleInvariant K υ := by
    exact ⟨completed, tail, hStackυ,
      by simpa [capacity] using hNodesTail,
      by simpa [power] using hWithinTail,
      hPartitionTail, hKυ,
      by simpa [power] using hPowerυ,
      hOutυ, hLowυ, hHighυ⟩
  refine ⟨υ, rAll, hIυ, hStackυ, ?_⟩
  have hdec := stepPending_nodes head tail
  rw [hPendingStep] at hdec
  omega

theorem zeroSort_outer_step
    (B K o : ℕ) (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hStack : StackArrays (.sort 0 o :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes (.sort 0 o :: tail) ≤
      sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K) (.sort 0 o :: tail))
    (hPartition : Partition K completed
      (.sort 0 o :: tail))
    (hK : σ.vars "sorter.copy.limit" = K)
    (hPower : σ.vars "schedule.power" =
      2 ^ Nat.clog 2 K)
    (hOut : σ.vars "schedule.out" =
      (completed.filter (keepPair K)).length)
    (hLowPrefix : PrefixFilled (lowWords K)
      (σ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length)
    (hHighPrefix : PrefixFilled (highWords K)
      (σ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length) :
    ∃ τ, Run B
        (.seq StrongSpernerBitonicStackRAM.popTask
          StrongSpernerBitonicStackRAM.processTask)
        σ τ 22 ∧ ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes (.sort 0 o :: tail) := by
  exact zero_outer_step B K (.sort 0 o)
    completed tail σ hB hPowerB hCapacityB
    (Or.inl rfl) rfl rfl rfl hStack hNodes
    hWithin hPartition hK hPower hOut
    hLowPrefix hHighPrefix

theorem zeroMerge_outer_step
    (B K o : ℕ) (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hStack : StackArrays (.merge 0 o :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes (.merge 0 o :: tail) ≤
      sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K) (.merge 0 o :: tail))
    (hPartition : Partition K completed
      (.merge 0 o :: tail))
    (hK : σ.vars "sorter.copy.limit" = K)
    (hPower : σ.vars "schedule.power" =
      2 ^ Nat.clog 2 K)
    (hOut : σ.vars "schedule.out" =
      (completed.filter (keepPair K)).length)
    (hLowPrefix : PrefixFilled (lowWords K)
      (σ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length)
    (hHighPrefix : PrefixFilled (highWords K)
      (σ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length) :
    ∃ τ, Run B
        (.seq StrongSpernerBitonicStackRAM.popTask
          StrongSpernerBitonicStackRAM.processTask)
        σ τ 22 ∧ ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes (.merge 0 o :: tail) := by
  exact zero_outer_step B K (.merge 0 o)
    completed tail σ hB hPowerB hCapacityB
    (Or.inr rfl) rfl rfl rfl hStack hNodes
    hWithin hPartition hK hPower hOut
    hLowPrefix hHighPrefix

end StrongSpernerBitonicZeroOuterRAM
end FairDivision.FE.Hardness
