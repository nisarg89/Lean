import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskBounds
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicLayerAlignment
import Mathlib.Tactic

/-!
# Completed and pending comparator-list partition

The physical stack has processed an unfiltered comparator prefix and
still represents an unfiltered suffix. Filtering their concatenation
always gives the checked restricted schedule. At a layer task this
identifies its local `prior/later` target with the final complete
schedule arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicTaskPartition

open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackTrace
open StrongSpernerBitonicNumericSchedule
open StrongSpernerBitonicLayerWords
open StrongSpernerBitonicLayerAlignment
open StrongSpernerSorterScheduleWords

def Partition
    (K : ℕ) (completed : List (ℕ × ℕ))
    (pending : List Task) : Prop :=
  ((completed ++ taskListPairs pending).filter
      (keepPair K)) =
    restrictedSortPairs K

theorem initial_partition (K : ℕ) :
    Partition K []
      [Task.sort (Nat.clog 2 K) 0] := by
  change
    (taskListPairs
      [Task.sort (Nat.clog 2 K) 0]).filter
        (keepPair K) = restrictedSortPairs K
  rw [initialTask_pairs]
  rfl

theorem partition_step
    (K : ℕ) (completed : List (ℕ × ℕ))
    (pending : List Task)
    (h : Partition K completed pending) :
    Partition K
      (completed ++ stepEmitted pending)
      (stepPending pending) := by
  unfold Partition at h ⊢
  rw [List.append_assoc,
    step_conservation]
  exact h

theorem compare_layer_target
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task)
    (h : Partition K completed
      (.compare level offset :: tail)) :
    targetPairs K 2 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) =
      restrictedSortPairs K := by
  unfold Partition at h
  simpa [targetPairs, taskListPairs,
    layerWords, compareLayerWords_eq_task,
    List.filter_append,
    List.append_assoc]
    using h

theorem cross_layer_target
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task)
    (h : Partition K completed
      (.cross level offset :: tail)) :
    targetPairs K 3 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) =
      restrictedSortPairs K := by
  unfold Partition at h
  simpa [targetPairs, taskListPairs,
    layerWords, crossLayerWords_eq_task,
    List.filter_append,
    List.append_assoc]
    using h

theorem compare_layer_target_columns
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task)
    (h : Partition K completed
      (.compare level offset :: tail)) :
    targetLow K 2 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) = lowWords K ∧
      targetHigh K 2 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) = highWords K := by
  have hp := compare_layer_target
    K level offset completed tail h
  constructor
  · simpa [targetLow, hp] using
      (lowWords_eq_pairs K).symm
  · simpa [targetHigh, hp] using
      (highWords_eq_pairs K).symm

theorem cross_layer_target_columns
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ))
    (tail : List Task)
    (h : Partition K completed
      (.cross level offset :: tail)) :
    targetLow K 3 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) = lowWords K ∧
      targetHigh K 3 level offset
        (completed.filter (keepPair K))
        ((taskListPairs tail).filter
          (keepPair K)) = highWords K := by
  have hp := cross_layer_target
    K level offset completed tail h
  constructor
  · simpa [targetLow, hp] using
      (lowWords_eq_pairs K).symm
  · simpa [targetHigh, hp] using
      (highWords_eq_pairs K).symm

theorem compare_layer_final_cursor
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ)) :
    cursorBefore K 2 level offset
        (2 ^ level)
        (completed.filter (keepPair K)) =
      ((completed ++
          taskPairs (.compare level offset)).filter
        (keepPair K)).length := by
  have hlength : (taskPairs (.compare level offset)).length =
      2 ^ level := by
    simpa only [compareLayerWords_eq_task] using
      (compareLayerWords_length level offset)
  have htake : (taskPairs (.compare level offset)).take (2 ^ level) =
      taskPairs (.compare level offset) := by
    simpa only [hlength] using
      (List.take_length (l := taskPairs (.compare level offset)))
  simp [cursorBefore, layerWords,
    compareLayerWords_eq_task, htake,
    List.filter_append, List.length_append]

theorem cross_layer_final_cursor
    (K level offset : ℕ)
    (completed : List (ℕ × ℕ)) :
    cursorBefore K 3 level offset
        (2 ^ level)
        (completed.filter (keepPair K)) =
      ((completed ++
          taskPairs (.cross level offset)).filter
        (keepPair K)).length := by
  have hlength : (taskPairs (.cross level offset)).length =
      2 ^ level := by
    simpa only [crossLayerWords_eq_task] using
      (crossLayerWords_length level offset)
  have htake : (taskPairs (.cross level offset)).take (2 ^ level) =
      taskPairs (.cross level offset) := by
    simpa only [hlength] using
      (List.take_length (l := taskPairs (.cross level offset)))
  simp [cursorBefore, layerWords,
    crossLayerWords_eq_task, htake,
    List.filter_append, List.length_append]

theorem partition_empty
    (K : ℕ) (completed : List (ℕ × ℕ))
    (h : Partition K completed []) :
    completed.filter (keepPair K) =
      restrictedSortPairs K := by
  simpa [Partition, taskListPairs]
    using h

end StrongSpernerBitonicTaskPartition
end FairDivision.FE.Hardness
