import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskExpansion
import Mathlib.Tactic

/-!
# A finite fuel measure for the physical comparator stack

Every stack pop consumes exactly one node of the recursive bitonic
task tree. This gives a finite, input-computable number of outer-loop
iterations and an exact ordered output invariant. It is the pure
simulation target for the fixed RAM command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicTaskFuel

open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicNumericSchedule

def mergeNodes : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 + 2 * mergeNodes k

def sortNodes : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      2 + 2 * sortNodes k + 2 * mergeNodes k

def taskNodes : Task → ℕ
  | .sort k _ => sortNodes k
  | .merge k _ => mergeNodes k
  | .compare _ _ => 1
  | .cross _ _ => 1

def taskListNodes (tasks : List Task) : ℕ :=
  (tasks.map taskNodes).sum

theorem taskNodes_pos (task : Task) :
    0 < taskNodes task := by
  cases task with
  | sort k o =>
      cases k <;> simp [taskNodes, sortNodes]
  | merge k o =>
      cases k <;> simp [taskNodes, mergeNodes]
  | compare k o => simp [taskNodes]
  | cross k o => simp [taskNodes]

theorem sort_expansion_nodes (k o : ℕ) :
    taskListNodes (expand (.sort k o)) + 1 =
      taskNodes (.sort k o) := by
  cases k with
  | zero =>
      simp [taskListNodes, expand, taskNodes,
        sortNodes]
  | succ k =>
      simp [taskListNodes, expand, taskNodes,
        sortNodes] <;> omega

theorem merge_expansion_nodes (k o : ℕ) :
    taskListNodes (expand (.merge k o)) + 1 =
      taskNodes (.merge k o) := by
  cases k with
  | zero =>
      simp [taskListNodes, expand, taskNodes,
        mergeNodes]
  | succ k =>
      simp [taskListNodes, expand, taskNodes,
        mergeNodes] <;> omega

theorem taskListNodes_append
    (xs ys : List Task) :
    taskListNodes (xs ++ ys) =
      taskListNodes xs + taskListNodes ys := by
  simp [taskListNodes, List.map_append,
    List.sum_append]

theorem taskListNodes_cons
    (task : Task) (tail : List Task) :
    taskListNodes (task :: tail) =
      taskNodes task + taskListNodes tail := by
  simp [taskListNodes]

theorem sort_replace_nodes
    (k o : ℕ) (tail : List Task) :
    taskListNodes (expand (.sort k o) ++ tail) + 1 =
      taskListNodes (.sort k o :: tail) := by
  rw [taskListNodes_append,
    taskListNodes_cons]
  have h := sort_expansion_nodes k o
  omega

theorem merge_replace_nodes
    (k o : ℕ) (tail : List Task) :
    taskListNodes (expand (.merge k o) ++ tail) + 1 =
      taskListNodes (.merge k o :: tail) := by
  rw [taskListNodes_append,
    taskListNodes_cons]
  have h := merge_expansion_nodes k o
  omega

/-- Pure last-in-first-out interpreter; each call spends one node. -/
def drain : ℕ → List Task → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, task :: tail =>
      match task with
      | .sort k o =>
          drain fuel (expand (.sort k o) ++ tail)
      | .merge k o =>
          drain fuel (expand (.merge k o) ++ tail)
      | .compare k o =>
          taskPairs (.compare k o) ++ drain fuel tail
      | .cross k o =>
          taskPairs (.cross k o) ++ drain fuel tail

theorem drain_correct (fuel : ℕ)
    (tasks : List Task)
    (h : taskListNodes tasks ≤ fuel) :
    drain fuel tasks = taskListPairs tasks := by
  induction fuel generalizing tasks with
  | zero =>
      cases tasks with
      | nil => rfl
      | cons task tail =>
          have hp := taskNodes_pos task
          rw [taskListNodes_cons] at h
          omega
  | succ fuel ih =>
      cases tasks with
      | nil => rfl
      | cons task tail =>
          cases task with
          | sort k o =>
              have hnext :
                  taskListNodes
                    (expand (.sort k o) ++ tail) ≤
                      fuel := by
                have hdec := sort_replace_nodes k o tail
                omega
              change drain fuel
                (expand (.sort k o) ++ tail) =
                  taskListPairs (.sort k o :: tail)
              rw [ih _ hnext]
              exact (taskListPairs_sort_replace
                k o tail).symm
          | merge k o =>
              have hnext :
                  taskListNodes
                    (expand (.merge k o) ++ tail) ≤
                      fuel := by
                have hdec := merge_replace_nodes k o tail
                omega
              change drain fuel
                (expand (.merge k o) ++ tail) =
                  taskListPairs (.merge k o :: tail)
              rw [ih _ hnext]
              exact (taskListPairs_merge_replace
                k o tail).symm
          | compare k o =>
              have hnext : taskListNodes tail ≤ fuel := by
                rw [taskListNodes_cons] at h
                simp [taskNodes] at h
                omega
              change taskPairs (.compare k o) ++
                drain fuel tail =
                  taskListPairs (.compare k o :: tail)
              rw [ih _ hnext]
              rfl
          | cross k o =>
              have hnext : taskListNodes tail ≤ fuel := by
                rw [taskListNodes_cons] at h
                simp [taskNodes] at h
                omega
              change taskPairs (.cross k o) ++
                drain fuel tail =
                  taskListPairs (.cross k o :: tail)
              rw [ih _ hnext]
              rfl

/-- Every pending stack entry consumes at least one task-tree node.
This turns the initial task-tree size into a safe physical stack
capacity, without a separate maximum-depth argument. -/
theorem taskList_length_le_nodes
    (tasks : List Task) :
    tasks.length ≤ taskListNodes tasks := by
  induction tasks with
  | nil => simp [taskListNodes]
  | cons task tail ih =>
      rw [taskListNodes_cons]
      simp only [List.length_cons]
      have hp := taskNodes_pos task
      omega

/-- Exact node count of the recursive merge tree. -/
theorem mergeNodes_closed (k : ℕ) :
    mergeNodes k + 2 = 3 * 2 ^ k := by
  induction k with
  | zero => simp [mergeNodes]
  | succ k ih =>
      simp only [mergeNodes, Nat.pow_succ]
      omega

/-- An additive closed form avoids truncated natural subtraction. -/
theorem sortNodes_closed (k : ℕ) :
    sortNodes k + 2 ^ k =
      3 * k * 2 ^ k + 2 := by
  induction k with
  | zero => simp [sortNodes]
  | succ k ih =>
      have hm := mergeNodes_closed k
      simp only [sortNodes, Nat.pow_succ]
      nlinarith [ih, hm]

/-- The covering power of two is at most twice the positive
size envelope. -/
theorem power_clog_le_double (K : ℕ) :
    2 ^ Nat.clog 2 K ≤ 2 * (K + 1) := by
  by_cases hsmall : K ≤ 1
  · interval_cases K <;> norm_num
  · have hgt : 1 < K := by omega
    have hp := Nat.pow_pred_clog_lt_self
      (by decide : 1 < 2) hgt
    cases hk : Nat.clog 2 K with
    | zero =>
        simp only [Nat.pow_zero]
        omega
    | succ j =>
        rw [hk] at hp
        simp only [Nat.pred_succ] at hp
        rw [Nat.pow_succ]
        omega

/-- The node-count stack capacity is polynomial in the public copy
count, even though the RAM command expands a recursive network. -/
theorem sortNodes_clog_poly (K : ℕ) :
    sortNodes (Nat.clog 2 K) ≤
      6 * (K + 1) ^ 2 + 2 := by
  let k := Nat.clog 2 K
  have htwo : 2 * K ≤ 2 ^ K :=
    Nat.mul_le_pow (by decide) K
  have hk : k ≤ K + 1 := by
    have h := Nat.clog_le_of_le_pow
      (show K ≤ 2 ^ K by omega)
    dsimp [k]
    omega
  have hpower : 2 ^ k ≤ 2 * (K + 1) := by
    simpa [k] using power_clog_le_double K
  have hmul :
      k * 2 ^ k ≤
        (K + 1) * (2 * (K + 1)) :=
    Nat.mul_le_mul hk hpower
  have hclosed := sortNodes_closed k
  change sortNodes k ≤ 6 * (K + 1) ^ 2 + 2
  nlinarith [Nat.zero_le (2 ^ k)]

/-- A positive sort node has room for its five pending children
inside any capacity bounding the remaining task-tree node count. -/
theorem sort_five_children_fit
    (capacity k o : ℕ) (tail : List Task)
    (h : taskListNodes
      (Task.sort (k + 1) o :: tail) ≤
        capacity) :
    tail.length + 5 ≤ capacity := by
  have htail := taskList_length_le_nodes tail
  rw [taskListNodes_cons] at h
  simp only [taskNodes, sortNodes] at h
  have hs : 0 < sortNodes k := by
    have hp := taskNodes_pos (Task.sort k o)
    simpa [taskNodes] using hp
  have hm : 0 < mergeNodes k := by
    have hp := taskNodes_pos (Task.merge k o)
    simpa [taskNodes] using hp
  omega

/-- The corresponding three-child capacity fact for a merge node. -/
theorem merge_three_children_fit
    (capacity k o : ℕ) (tail : List Task)
    (h : taskListNodes
      (Task.merge (k + 1) o :: tail) ≤
        capacity) :
    tail.length + 3 ≤ capacity := by
  have htail := taskList_length_le_nodes tail
  rw [taskListNodes_cons] at h
  simp only [taskNodes, mergeNodes] at h
  have hm : 0 < mergeNodes k := by
    have hp := taskNodes_pos (Task.merge k o)
    simpa [taskNodes] using hp
  omega

theorem initial_drain_exact (K : ℕ) :
    drain (sortNodes (Nat.clog 2 K))
      [Task.sort (Nat.clog 2 K) 0] =
        sortPairs (Nat.clog 2 K) := by
  have hnodes :
      taskListNodes [Task.sort (Nat.clog 2 K) 0] ≤
        sortNodes (Nat.clog 2 K) := by
    simp [taskListNodes, taskNodes]
  exact (drain_correct _ _ hnodes).trans
    (initialTask_pairs K)

end StrongSpernerBitonicTaskFuel
end FairDivision.FE.Hardness
