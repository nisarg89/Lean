import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicNumericSchedule
import Mathlib.Tactic

/-!
# Explicit stack tasks for a fixed bitonic schedule generator

The physical generator uses a stack rather than constructing a Lean
comparator list in the input state.  These pure lemmas identify the
exact ordered output of each stack expansion.  The RAM implementation
stores each task's tag, level, and offset in three arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicTaskExpansion

open StrongSpernerBitonicNumericSchedule

inductive Task where
  | sort (level offset : ℕ)
  | merge (level offset : ℕ)
  | compare (level offset : ℕ)
  | cross (level offset : ℕ)
  deriving DecidableEq

/-- The comparator pairs eventually emitted by one stack task. -/
def taskPairs : Task → List (ℕ × ℕ)
  | .sort k o => shiftPairs o (sortPairs k)
  | .merge k o => shiftPairs o (mergePairs k)
  | .compare k o => shiftPairs o (comparePairs k)
  | .cross k o => shiftPairs o (crossPairs k)

/-- Children are listed in the order in which a last-in-first-out
physical stack must process them. -/
def expand : Task → List Task
  | .sort 0 _ => []
  | .sort (k + 1) o =>
      [.sort k o,
       .sort k (o + 2 ^ k),
       .cross k o,
       .merge k o,
       .merge k (o + 2 ^ k)]
  | .merge 0 _ => []
  | .merge (k + 1) o =>
      [.compare k o,
       .merge k o,
       .merge k (o + 2 ^ k)]
  | .compare k o => [.compare k o]
  | .cross k o => [.cross k o]

theorem shiftPairs_append (o : ℕ)
    (xs ys : List (ℕ × ℕ)) :
    shiftPairs o (xs ++ ys) =
      shiftPairs o xs ++ shiftPairs o ys := by
  simp [shiftPairs]

theorem shiftPairs_shiftPairs (a b : ℕ)
    (xs : List (ℕ × ℕ)) :
    shiftPairs a (shiftPairs b xs) =
      shiftPairs (a + b) xs := by
  simp [shiftPairs, List.map_map, Nat.add_assoc]

theorem shiftPairs_zero (xs : List (ℕ × ℕ)) :
    shiftPairs 0 xs = xs := by
  simp [shiftPairs]

/-- Expanding a sort task preserves its exact ordered comparator list. -/
theorem taskPairs_sort_expand (k o : ℕ) :
    taskPairs (.sort k o) =
      (expand (.sort k o)).flatMap taskPairs := by
  cases k with
  | zero =>
      simp [taskPairs, expand, sortPairs,
        shiftPairs]
  | succ k =>
      simp [taskPairs, expand, sortPairs,
        shiftPairs_append, shiftPairs_shiftPairs,
        shiftPairs_zero, Nat.add_assoc]

/-- Expanding a merge task preserves its exact ordered comparator list. -/
theorem taskPairs_merge_expand (k o : ℕ) :
    taskPairs (.merge k o) =
      (expand (.merge k o)).flatMap taskPairs := by
  cases k with
  | zero =>
      simp [taskPairs, expand, mergePairs,
        shiftPairs]
  | succ k =>
      simp [taskPairs, expand, mergePairs,
        shiftPairs_append, shiftPairs_shiftPairs,
        shiftPairs_zero, Nat.add_assoc]

/-- Logical direct-push order. The fixed RAM sort command implements
this order by reusing the merge expansion, popping its comparison
child, and pushing the cross and two sort children. -/
def sortPushOrder (k o : ℕ) : List Task :=
  [.merge k (o + 2 ^ k),
   .merge k o,
   .cross k o,
   .sort k (o + 2 ^ k),
   .sort k o]

def mergePushOrder (k o : ℕ) : List Task :=
  [.merge k (o + 2 ^ k),
   .merge k o,
   .compare k o]

def pushAllPending
    (pending order : List Task) : List Task :=
  order.foldl (fun acc child => child :: acc)
    pending

theorem pushAllPending_eq_reverse_append
    (pending order : List Task) :
    pushAllPending pending order =
      order.reverse ++ pending := by
  induction order generalizing pending with
  | nil => rfl
  | cons child tail ih =>
      simp [pushAllPending,
        List.foldl_cons, ih,
        List.reverse_cons,
        List.append_assoc]

theorem sortPushOrder_reverse (k o : ℕ) :
    (sortPushOrder k o).reverse =
      expand (.sort (k + 1) o) := by
  rfl

theorem mergePushOrder_reverse (k o : ℕ) :
    (mergePushOrder k o).reverse =
      expand (.merge (k + 1) o) := by
  rfl

def taskListPairs (tasks : List Task) :
    List (ℕ × ℕ) :=
  tasks.flatMap taskPairs

/-- One stack expansion is semantics-preserving in any pending tail. -/
theorem taskListPairs_sort_replace
    (k o : ℕ) (pending : List Task) :
    taskListPairs (Task.sort k o :: pending) =
      taskListPairs (expand (.sort k o) ++ pending) := by
  simp [taskListPairs, taskPairs_sort_expand]

theorem taskListPairs_merge_replace
    (k o : ℕ) (pending : List Task) :
    taskListPairs (Task.merge k o :: pending) =
      taskListPairs (expand (.merge k o) ++ pending) := by
  simp [taskListPairs, taskPairs_merge_expand]

theorem initialTask_pairs (K : ℕ) :
    taskListPairs [Task.sort (Nat.clog 2 K) 0] =
      sortPairs (Nat.clog 2 K) := by
  simp [taskListPairs, taskPairs, shiftPairs_zero]

end StrongSpernerBitonicTaskExpansion
end FairDivision.FE.Hardness
