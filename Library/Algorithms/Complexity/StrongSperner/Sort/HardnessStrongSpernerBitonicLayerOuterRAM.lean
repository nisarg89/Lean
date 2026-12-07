import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicZeroOuterRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerDispatchRAM
import Mathlib.Tactic

/-!
# One complete outer-loop iteration for a bitonic comparator layer

A compare or cross task is popped, its candidate pairs are scanned by
one fixed counted RAM loop, and the global checked comparator-column
prefixes are restored.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicLayerOuterRAM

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
open StrongSpernerBitonicLayerDispatchRAM
open StrongSpernerBitonicLayerAlignment
open StrongSpernerBitonicLayerWords
open StrongSpernerSorterScheduleWords

/-- Common physical proof for the two layer tags. The four supplied
identities are proved by the compare and cross corollaries below. -/
theorem layer_outer_step
    (B K tag level offset : ℕ)
    (head : Task)
    (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B)
    (hKB : K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hTagValue : tag = 2 ∨ tag = 3)
    (hHeadTag : taskTag head = tag)
    (hHeadLevel : taskLevel head = level)
    (hHeadOffset : taskOffset head = offset)
    (hGeometry : offset + 2 ^ (level + 1) ≤
      2 ^ Nat.clog 2 K)
    (hPendingStep : stepPending (head :: tail) = tail)
    (hEmittedStep : stepEmitted (head :: tail) =
      taskPairs head)
    (hTargetColumns :
      targetLow K tag level offset
          (completed.filter (keepPair K))
          ((taskListPairs tail).filter (keepPair K)) =
        lowWords K ∧
      targetHigh K tag level offset
          (completed.filter (keepPair K))
          ((taskListPairs tail).filter (keepPair K)) =
        highWords K)
    (hFinalCursor :
      cursorBefore K tag level offset (2 ^ level)
        (completed.filter (keepPair K)) =
      ((completed ++ taskPairs head).filter
        (keepPair K)).length)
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
        σ τ (44 * 2 ^ level + 27) ∧
      ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes (head :: tail) := by
  let capacity := sortNodes (Nat.clog 2 K)
  let power := 2 ^ Nat.clog 2 K
  let prior := completed.filter (keepPair K)
  let later := (taskListPairs tail).filter (keepPair K)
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
  have hTagυ : υ.vars "schedule.tag" = tag := by
    simpa [υ, poppedState] using hHeadTag
  have hLevelυ : υ.vars "schedule.level" = level := by
    simpa [υ, poppedState] using hHeadLevel
  have hOffsetυ : υ.vars "schedule.offset" = offset := by
    simpa [υ, poppedState] using hHeadOffset
  have hKυ : υ.vars "sorter.copy.limit" = K := by
    rw [rPop.frame_var
      "sorter.copy.limit" (by decide)]
    exact hK
  have hOutυ : υ.vars "schedule.out" = prior.length := by
    rw [rPop.frame_var
      "schedule.out" (by decide)]
    exact hOut
  have hLowυ : PrefixFilled
      (targetLow K tag level offset prior later)
      (υ.arrs "sorter.schedule.low") prior.length := by
    rw [hTargetColumns.1]
    rw [rPop.frame_arr
      "sorter.schedule.low" (by decide)]
    exact hLowPrefix
  have hHighυ : PrefixFilled
      (targetHigh K tag level offset prior later)
      (υ.arrs "sorter.schedule.high") prior.length := by
    rw [hTargetColumns.2]
    rw [rPop.frame_arr
      "sorter.schedule.high" (by decide)]
    exact hHighPrefix
  have hTargetLength :
      (targetPairs K tag level offset
        prior later).length =
          (lowWords K).length := by
    rw [← hTargetColumns.1]
    simp [targetLow, prior, later]
  have hTargetB :
      (targetPairs K tag level offset
        prior later).length + 1 < B := by
    omega
  obtain ⟨τ, rProcess, hStackτ,
    hOutτ, hLowτ, hHighτ⟩ :=
    processLayerTask_run B capacity K tag
      level offset power prior later tail υ
      hStackυ hTagValue hTagυ hLevelυ
      hOffsetυ hKυ hOutυ hLowυ hHighυ
      hB hKB
      (by simpa [power] using hGeometry)
      (by simpa [power] using hPowerB)
      hTargetB
  have rAll : Run B
      (.seq StrongSpernerBitonicStackRAM.popTask
        StrongSpernerBitonicStackRAM.processTask)
      σ τ (44 * 2 ^ level + 27) := by
    exact (rPop.seq rProcess).mono (by omega)
  let completedNext := completed ++ taskPairs head
  have hNodesTail : taskListNodes tail ≤ capacity := by
    have hdec := stepPending_nodes head tail
    rw [hPendingStep] at hdec
    omega
  have hWithinTail : TasksWithin power tail := by
    intro task ht
    exact hWithin task (by simp [ht])
  have hPartitionNext :
      Partition K completedNext tail := by
    have hp := partition_step K completed
      (head :: tail) hPartition
    simpa [completedNext,
      hPendingStep, hEmittedStep]
      using hp
  have hKτ : τ.vars "sorter.copy.limit" = K := by
    rw [rAll.frame_var
      "sorter.copy.limit" (by decide)]
    exact hK
  have hPowerτ : τ.vars "schedule.power" = power := by
    rw [rAll.frame_var
      "schedule.power" (by decide)]
    exact hPower
  have hOutNext : τ.vars "schedule.out" =
      (completedNext.filter (keepPair K)).length := by
    simpa [completedNext, hFinalCursor,
      prior] using hOutτ
  have hLowNext : PrefixFilled (lowWords K)
      (τ.arrs "sorter.schedule.low")
      (completedNext.filter (keepPair K)).length := by
    rw [← hTargetColumns.1]
    simpa [completedNext, hFinalCursor,
      prior] using hLowτ
  have hHighNext : PrefixFilled (highWords K)
      (τ.arrs "sorter.schedule.high")
      (completedNext.filter (keepPair K)).length := by
    rw [← hTargetColumns.2]
    simpa [completedNext, hFinalCursor,
      prior] using hHighτ
  have hIτ : ScheduleInvariant K τ := by
    exact ⟨completedNext, tail, hStackτ,
      by simpa [capacity] using hNodesTail,
      by simpa [power] using hWithinTail,
      hPartitionNext, hKτ,
      by simpa [power] using hPowerτ,
      hOutNext, hLowNext, hHighNext⟩
  refine ⟨τ, rAll, hIτ,
    by simpa [capacity] using hStackτ, ?_⟩
  have hdec := stepPending_nodes head tail
  rw [hPendingStep] at hdec
  omega

theorem compare_outer_step
    (B K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B) (hKB : K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hStack : StackArrays
      (.compare level offset :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes
      (.compare level offset :: tail) ≤
        sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K)
      (.compare level offset :: tail))
    (hPartition : Partition K completed
      (.compare level offset :: tail))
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
        σ τ (44 * 2 ^ level + 27) ∧
      ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes
          (.compare level offset :: tail) := by
  have hg : offset + 2 ^ (level + 1) ≤
      2 ^ Nat.clog 2 K :=
    hWithin (.compare level offset)
      (by simp)
  exact layer_outer_step B K 2 level offset
    (.compare level offset) completed tail σ
    hB hKB hPowerB hCapacityB hOutputB
    (Or.inl rfl) rfl rfl rfl hg rfl rfl
    (compare_layer_target_columns K level
      offset completed tail hPartition)
    (compare_layer_final_cursor K level
      offset completed)
    hStack hNodes hWithin hPartition hK hPower
    hOut hLowPrefix hHighPrefix

theorem cross_outer_step
    (B K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task) (σ : Env)
    (hB : 3 < B) (hKB : K < B)
    (hPowerB : 2 ^ Nat.clog 2 K < B)
    (hCapacityB : sortNodes (Nat.clog 2 K) < B)
    (hOutputB : (lowWords K).length + 1 < B)
    (hStack : StackArrays
      (.cross level offset :: tail)
      (sortNodes (Nat.clog 2 K)) σ)
    (hNodes : taskListNodes
      (.cross level offset :: tail) ≤
        sortNodes (Nat.clog 2 K))
    (hWithin : TasksWithin
      (2 ^ Nat.clog 2 K)
      (.cross level offset :: tail))
    (hPartition : Partition K completed
      (.cross level offset :: tail))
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
        σ τ (44 * 2 ^ level + 27) ∧
      ScheduleInvariant K τ ∧
      StackArrays tail
        (sortNodes (Nat.clog 2 K)) τ ∧
      taskListNodes tail <
        taskListNodes
          (.cross level offset :: tail) := by
  have hg : offset + 2 ^ (level + 1) ≤
      2 ^ Nat.clog 2 K :=
    hWithin (.cross level offset)
      (by simp)
  exact layer_outer_step B K 3 level offset
    (.cross level offset) completed tail σ
    hB hKB hPowerB hCapacityB hOutputB
    (Or.inr rfl) rfl rfl rfl hg rfl rfl
    (cross_layer_target_columns K level
      offset completed tail hPartition)
    (cross_layer_final_cursor K level
      offset completed)
    hStack hNodes hWithin hPartition hK hPower
    hOut hLowPrefix hHighPrefix

end StrongSpernerBitonicLayerOuterRAM
end FairDivision.FE.Hardness
