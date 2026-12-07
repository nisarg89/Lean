import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskFuel
import Mathlib.Tactic

/-!
# Exact outer-loop trace of the fixed bitonic task stack

The RAM program pops one task per outer iteration. These definitions
give its finite pure trace: the pending task list and the comparator
pairs emitted at that iteration. Conservation and decreasing-node
lemmas are the main invariants for a later `Run` proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackTrace

open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicTaskFuel
open StrongSpernerBitonicNumericSchedule

def stepPending : List Task → List Task
  | [] => []
  | .sort k o :: tail =>
      expand (.sort k o) ++ tail
  | .merge k o :: tail =>
      expand (.merge k o) ++ tail
  | .compare _ _ :: tail => tail
  | .cross _ _ :: tail => tail

def stepEmitted : List Task → List (ℕ × ℕ)
  | .compare k o :: _ =>
      taskPairs (.compare k o)
  | .cross k o :: _ =>
      taskPairs (.cross k o)
  | _ => []

theorem stepPending_nodes
    (task : Task) (tail : List Task) :
    taskListNodes
        (stepPending (task :: tail)) + 1 =
      taskListNodes (task :: tail) := by
  cases task with
  | sort k o =>
      exact sort_replace_nodes k o tail
  | merge k o =>
      exact merge_replace_nodes k o tail
  | compare k o =>
      simp [stepPending, taskListNodes_cons,
        taskNodes, Nat.add_comm]
  | cross k o =>
      simp [stepPending, taskListNodes_cons,
        taskNodes, Nat.add_comm]

/-- The emitted prefix plus the pending suffix always equals the
comparator list before the pop. -/
theorem step_conservation
    (tasks : List Task) :
    stepEmitted tasks ++
      taskListPairs (stepPending tasks) =
        taskListPairs tasks := by
  cases tasks with
  | nil => rfl
  | cons task tail =>
      cases task with
      | sort k o =>
          simpa [stepEmitted, stepPending]
            using (taskListPairs_sort_replace
              k o tail).symm
      | merge k o =>
          simpa [stepEmitted, stepPending]
            using (taskListPairs_merge_replace
              k o tail).symm
      | compare k o =>
          rfl
      | cross k o =>
          rfl

/-- Exactly `fuel` outer steps, recording their ordered output. -/
def trace : ℕ → List Task →
    List (ℕ × ℕ) × List Task
  | 0, tasks => ([], tasks)
  | fuel + 1, tasks =>
      let head := stepEmitted tasks
      let next := trace fuel (stepPending tasks)
      (head ++ next.1, next.2)

theorem trace_conservation
    (fuel : ℕ) (tasks : List Task) :
    (trace fuel tasks).1 ++
      taskListPairs (trace fuel tasks).2 =
        taskListPairs tasks := by
  induction fuel generalizing tasks with
  | zero =>
      simp [trace]
  | succ fuel ih =>
      change (stepEmitted tasks ++
          (trace fuel (stepPending tasks)).1) ++
          taskListPairs
            (trace fuel (stepPending tasks)).2 =
        taskListPairs tasks
      rw [List.append_assoc, ih]
      exact step_conservation tasks

theorem taskListNodes_zero_iff_nil
    (tasks : List Task) :
    taskListNodes tasks = 0 ↔ tasks = [] := by
  constructor
  · intro h
    cases tasks with
    | nil => rfl
    | cons task tail =>
        have hp := taskNodes_pos task
        rw [taskListNodes_cons] at h
        omega
  · intro h
    rcases h with rfl
    rfl

/-- Before the tree is exhausted, each outer pop decreases the
pending node count by exactly one. -/
theorem trace_nodes (fuel : ℕ)
    (tasks : List Task)
    (h : fuel ≤ taskListNodes tasks) :
    taskListNodes (trace fuel tasks).2 + fuel =
      taskListNodes tasks := by
  induction fuel generalizing tasks with
  | zero =>
      simp [trace]
  | succ fuel ih =>
      have hnonempty : tasks ≠ [] := by
        intro heq
        rw [heq] at h
        simp [taskListNodes] at h
      obtain ⟨task, tail, rfl⟩ :=
        List.exists_cons_of_ne_nil hnonempty
      have hstep := stepPending_nodes task tail
      have hnext :
          fuel ≤
            taskListNodes
              (stepPending (task :: tail)) := by
        omega
      simpa only [trace] using
        (show taskListNodes
            (trace fuel
              (stepPending (task :: tail))).2 +
                (fuel + 1) =
              taskListNodes (task :: tail) by
          have hrec := ih _ hnext
          omega)

/-- The exact number of tree nodes empties the pending stack and
emits the whole comparator list. -/
theorem trace_complete
    (tasks : List Task) :
    (trace (taskListNodes tasks) tasks).2 = [] ∧
      (trace (taskListNodes tasks) tasks).1 =
        taskListPairs tasks := by
  have hnodes := trace_nodes
    (taskListNodes tasks) tasks (le_refl _)
  have hempty :
      (trace (taskListNodes tasks) tasks).2 = [] :=
    (taskListNodes_zero_iff_nil _).mp
      (by omega)
  refine ⟨hempty, ?_⟩
  have hnil : taskListPairs ([] : List Task) = [] := rfl
  simpa only [hempty, hnil, List.append_nil] using
    trace_conservation
      (taskListNodes tasks) tasks

theorem initial_trace_exact (K : ℕ) :
    (trace (sortNodes (Nat.clog 2 K))
      [Task.sort (Nat.clog 2 K) 0]).1 =
        sortPairs (Nat.clog 2 K) := by
  have hcount :
      taskListNodes
        [Task.sort (Nat.clog 2 K) 0] =
          sortNodes (Nat.clog 2 K) := by
    simp [taskListNodes, taskNodes]
  rw [← hcount]
  exact (trace_complete _).2.trans
    (initialTask_pairs K)

/-- The exact filtered output expected from the physical stack
command is the checked sorter schedule, column by column. -/
theorem initial_trace_lowWords (K : ℕ) :
    (((trace (sortNodes (Nat.clog 2 K))
      [Task.sort (Nat.clog 2 K) 0]).1).filter
        (fun p => decide (p.1 < K ∧ p.2 < K))).map
          Prod.fst =
      StrongSpernerSorterScheduleWords.lowWords K := by
  rw [initial_trace_exact]
  exact (StrongSpernerBitonicNumericSchedule.lowWords_eq_pairs K).symm

theorem initial_trace_highWords (K : ℕ) :
    (((trace (sortNodes (Nat.clog 2 K))
      [Task.sort (Nat.clog 2 K) 0]).1).filter
        (fun p => decide (p.1 < K ∧ p.2 < K))).map
          Prod.snd =
      StrongSpernerSorterScheduleWords.highWords K := by
  rw [initial_trace_exact]
  exact (StrongSpernerBitonicNumericSchedule.highWords_eq_pairs K).symm

end StrongSpernerBitonicStackTrace
end FairDivision.FE.Hardness
