import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskPartition
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackState
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterStepLoadRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Global physical comparator-schedule invariant

The invariant relates the three task-stack arrays, the completed
unfiltered comparator prefix, the remaining tasks, and both restricted
output columns. Its initial and empty-stack consequences are proved
here. The one-iteration RAM preservation is the remaining outer-loop
leaf.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicScheduleInvariant

open Lax808846Proofs.Imp
open MarketTagArrayPrefix
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicTaskBounds
open StrongSpernerBitonicTaskPartition
open StrongSpernerBitonicStackState
open StrongSpernerBitonicLayerWords
open StrongSpernerBitonicNumericSchedule
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterStepLoadRAM

def ScheduleInvariant
    (K : ℕ) (σ : Env) : Prop :=
  let k := Nat.clog 2 K
  let capacity := sortNodes k
  let power := 2 ^ k
  ∃ (completed : List (ℕ × ℕ))
      (pending : List Task),
    StackArrays pending capacity σ ∧
    taskListNodes pending ≤ capacity ∧
    TasksWithin power pending ∧
    Partition K completed pending ∧
    σ.vars "sorter.copy.limit" = K ∧
    σ.vars "schedule.power" = power ∧
    σ.vars "schedule.out" =
      (completed.filter (keepPair K)).length ∧
    PrefixFilled (lowWords K)
      (σ.arrs "sorter.schedule.low")
      (completed.filter (keepPair K)).length ∧
    PrefixFilled (highWords K)
      (σ.arrs "sorter.schedule.high")
      (completed.filter (keepPair K)).length

theorem initial_schedule_invariant
    (K : ℕ) (σ : Env)
    (hStack : StackArrays
      [Task.sort (Nat.clog 2 K) 0]
      (sortNodes (Nat.clog 2 K)) σ)
    (hK : σ.vars "sorter.copy.limit" = K)
    (hPower : σ.vars "schedule.power" =
      2 ^ Nat.clog 2 K)
    (hOut : σ.vars "schedule.out" = 0)
    (hLowLength :
      (σ.arrs "sorter.schedule.low").length =
        (lowWords K).length)
    (hHighLength :
      (σ.arrs "sorter.schedule.high").length =
        (highWords K).length) :
    ScheduleInvariant K σ := by
  refine ⟨[],
    [Task.sort (Nat.clog 2 K) 0],
    hStack, ?_, initial_within K,
    initial_partition K,
    hK, hPower, ?_, ?_, ?_⟩
  · simp [taskListNodes, taskNodes]
  · simpa using hOut
  · simpa using
      PrefixFilled.zero (lowWords K)
        (σ.arrs "sorter.schedule.low")
        hLowLength
  · simpa using
      PrefixFilled.zero (highWords K)
        (σ.arrs "sorter.schedule.high")
        hHighLength

/-- Once the pending stack is empty, the two output columns exactly
equal the checked comparator schedule. -/
theorem schedule_invariant_finish
    (K : ℕ) (σ : Env)
    (hI : ScheduleInvariant K σ)
    (hEmpty : σ.vars "schedule.sp" = 0) :
    ScheduleArrays K σ := by
  rcases hI with
    ⟨completed, pending, hStack,
      hNodes, hWithin, hPartition,
      hK, hPower, hOut,
      hLowPrefix, hHighPrefix⟩
  have hPending : pending = [] := by
    have hSp := hStack.1
    rw [hEmpty] at hSp
    exact List.length_eq_zero_iff.mp hSp.symm
  subst pending
  have hCompleted :=
    partition_empty K completed hPartition
  have hLowCursor :
      (completed.filter
        (keepPair K)).length =
          (lowWords K).length := by
    rw [hCompleted, lowWords_eq_pairs]
    simp
  have hHighCursor :
      (completed.filter
        (keepPair K)).length =
          (highWords K).length := by
    rw [hCompleted, highWords_eq_pairs]
    simp
  constructor
  · exact PrefixFilled.finish
      (lowWords K)
      (σ.arrs "sorter.schedule.low")
      (by simpa [hLowCursor]
        using hLowPrefix)
  · exact PrefixFilled.finish
      (highWords K)
      (σ.arrs "sorter.schedule.high")
      (by simpa [hHighCursor]
        using hHighPrefix)

/-- The physical output cursor also equals the checked network
length when the task stack is empty. -/
theorem schedule_invariant_finish_cursor
    (K : ℕ) (σ : Env)
    (hI : ScheduleInvariant K σ)
    (hEmpty : σ.vars "schedule.sp" = 0) :
    σ.vars "schedule.out" =
      (lowWords K).length := by
  rcases hI with
    ⟨completed, pending, hStack,
      hNodes, hWithin, hPartition,
      hK, hPower, hOut,
      hLowPrefix, hHighPrefix⟩
  have hPending : pending = [] := by
    have hSp := hStack.1
    rw [hEmpty] at hSp
    exact List.length_eq_zero_iff.mp hSp.symm
  subst pending
  have hCompleted :=
    partition_empty K completed hPartition
  rw [hOut, hCompleted, lowWords_eq_pairs]
  exact (List.length_map _).symm

end StrongSpernerBitonicScheduleInvariant
end FairDivision.FE.Hardness
