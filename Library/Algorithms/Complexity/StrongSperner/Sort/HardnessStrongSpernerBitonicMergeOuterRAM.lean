import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicScheduleSetupRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicMergeDispatchRAM
import Mathlib.Tactic

/-!
# One complete outer-loop iteration for a positive merge task

The iteration physically pops the merge task, computes its three child
tasks, and reestablishes the global schedule invariant without writing
a comparator. Its task-node potential decreases by one.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicMergeOuterRAM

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
open StrongSpernerBitonicMergeDispatchRAM
open StrongSpernerBitonicLayerWords
open StrongSpernerSorterScheduleWords

theorem positiveMerge_outer_step
    (B K k o : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task)
    (σ : Env)
    (hB : 3 < B)
    (hPowerB :
      2 ^ Nat.clog 2 K < B)
    (hCapacityB :
      sortNodes (Nat.clog 2 K) < B)
    (hStack : StackArrays
      (Task.merge (k + 1) o :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes
      (Task.merge (k + 1) o :: tail) ≤
        sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K)
      (Task.merge (k + 1) o :: tail))
    (hPartition : Partition K completed
      (Task.merge (k + 1) o :: tail))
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
        σ τ 74 ∧
      ScheduleInvariant K τ ∧
      StackArrays
        (expand (.merge (k + 1) o) ++ tail)
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes
          (expand (.merge (k + 1) o) ++ tail) <
        taskListNodes
          (.merge (k + 1) o :: tail) := by
  let capacity := sortNodes (Nat.clog 2 K)
  let power := 2 ^ Nat.clog 2 K
  let head := Task.merge (k + 1) o
  have hHeadWithin :
      TaskWithin power head :=
    hWithin head (by simp [head])
  obtain ⟨hTagB, hLevelB,
    hOffsetB⟩ :=
    task_fields_bound B power head hB
      (by simpa [power] using hPowerB)
      hHeadWithin
  have hSpB : (head :: tail).length < B :=
    (taskList_length_le_nodes (head :: tail)).trans_lt (hNodes.trans_lt hCapacityB)
  let υ := poppedState σ (head :: tail).length
    (taskTag head) (taskLevel head) (taskOffset head)
  obtain ⟨rPop, hStackυ⟩ :=
    popTask_stack_run B capacity head tail σ hStack hSpB hTagB hLevelB hOffsetB
  have hLevelυ :
      υ.vars "schedule.level" = k + 1 := by
    simp [υ, poppedState,
      head, taskLevel]
  have hTagυ :
      υ.vars "schedule.tag" = 1 := by
    simp [υ, poppedState,
      head, taskTag]
  have hOffsetυ :
      υ.vars "schedule.offset" = o := by
    simp [υ, poppedState,
      head, taskOffset]
  have hRightB : o + 2 ^ k < B := by
    have hp : o + 2 ^ (k + 1) ≤ power :=
      hHeadWithin
    simp only [Nat.pow_succ] at hp
    omega
  have hFit : tail.length + 3 ≤ capacity :=
    merge_three_children_fit
      capacity k o tail
      (by simpa [capacity, head]
        using hNodes)
  obtain ⟨τ, rProcess, hStackτ, hOutFrame, hLowFrame, hHighFrame⟩ :=
    processPositiveMerge_run
      B capacity k o tail υ
      hStackυ hTagυ hLevelυ hOffsetυ
      hB (by simpa [head, taskLevel] using hLevelB)
      hRightB hFit (hFit.trans_lt hCapacityB)
  have rAll : Run B
      (.seq StrongSpernerBitonicStackRAM.popTask
        StrongSpernerBitonicStackRAM.processTask)
      σ τ 74 := by
    simpa using rPop.seq rProcess
  have hNodesNew :
      taskListNodes
          (expand (.merge (k + 1) o) ++ tail) ≤
        capacity := by
    have hdec :
        taskListNodes
            (expand (.merge (k + 1) o) ++ tail) + 1 =
          taskListNodes
            (.merge (k + 1) o :: tail) := by
      simpa [stepPending, head] using
        stepPending_nodes head tail
    omega
  have hWithinNew :
      TasksWithin power
        (expand (.merge (k + 1) o) ++ tail) := by
    simpa [stepPending, head] using
      stepPending_within power
        (head :: tail) hWithin
  have hPartitionNew :
      Partition K completed
        (expand (.merge (k + 1) o) ++ tail) := by
    have hp := partition_step K completed
      (head :: tail) hPartition
    simpa [stepPending, stepEmitted,
      head] using hp
  have hOutτ :
      τ.vars "schedule.out" =
        (completed.filter (keepPair K)).length := by
    rw [hOutFrame, rPop.frame_var "schedule.out" (by decide)]
    exact hOut
  have hKτ :
      τ.vars "sorter.copy.limit" = K := by
    rw [rAll.frame_var
      "sorter.copy.limit" (by decide)]
    exact hK
  have hPowerτ :
      τ.vars "schedule.power" = power := by
    rw [rAll.frame_var
      "schedule.power" (by decide)]
    exact hPower
  have hLowτ : PrefixFilled (lowWords K)
      (τ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length := by
    rw [hLowFrame, rPop.frame_arr "sorter.schedule.low" (by decide)]
    exact hLowPrefix
  have hHighτ : PrefixFilled (highWords K)
      (τ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length := by
    rw [hHighFrame, rPop.frame_arr "sorter.schedule.high" (by decide)]
    exact hHighPrefix
  have hIτ : ScheduleInvariant K τ := by
    exact ⟨completed,
      expand (.merge (k + 1) o) ++ tail,
      by simpa [capacity] using hStackτ,
      by simpa [capacity] using hNodesNew,
      by simpa [power] using hWithinNew,
      hPartitionNew, hKτ,
      by simpa [power] using hPowerτ,
      hOutτ, hLowτ, hHighτ⟩
  refine ⟨τ, rAll, hIτ,
    by simpa [capacity] using hStackτ, ?_⟩
  have hdec :
      taskListNodes
          (expand (.merge (k + 1) o) ++ tail) + 1 =
        taskListNodes
          (.merge (k + 1) o :: tail) := by
    simpa [stepPending, head] using
      stepPending_nodes head tail
  omega

end StrongSpernerBitonicMergeOuterRAM
end FairDivision.FE.Hardness
