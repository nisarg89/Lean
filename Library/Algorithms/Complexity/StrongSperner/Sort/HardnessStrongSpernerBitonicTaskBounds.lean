import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackTrace
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackPrefix
import Mathlib.Tactic

/-!
# Uniform numeric bounds for every pending bitonic task

All task intervals lie inside the initial `2^clog₂ K` wire range.
Expansion preserves this invariant. It supplies every intermediate
bounded-arithmetic premise of the physical child pushes and layer
emitter.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicTaskBounds

open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackTrace
open StrongSpernerBitonicStackPrefix

def TaskWithin (power : ℕ) : Task → Prop
  | .sort k o => o + 2 ^ k ≤ power
  | .merge k o => o + 2 ^ k ≤ power
  | .compare k o => o + 2 ^ (k + 1) ≤ power
  | .cross k o => o + 2 ^ (k + 1) ≤ power

def TasksWithin (power : ℕ)
    (tasks : List Task) : Prop :=
  ∀ task ∈ tasks, TaskWithin power task

theorem sort_children_within
    (power k o : ℕ)
    (h : TaskWithin power
      (.sort (k + 1) o)) :
    TasksWithin power
      (expand (.sort (k + 1) o)) := by
  intro task hmem
  simp [expand] at hmem
  rcases hmem with rfl | rfl | rfl |
    rfl | rfl <;>
    simp [TaskWithin, TaskWithin] at h ⊢ <;>
    simp only [Nat.pow_succ] at h ⊢ <;>
    omega

theorem merge_children_within
    (power k o : ℕ)
    (h : TaskWithin power
      (.merge (k + 1) o)) :
    TasksWithin power
      (expand (.merge (k + 1) o)) := by
  intro task hmem
  simp [expand] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    simp [TaskWithin] at h ⊢ <;>
    simp only [Nat.pow_succ] at h ⊢ <;>
    omega

theorem sort_expand_within
    (power k o : ℕ)
    (h : TaskWithin power
      (.sort k o)) :
    TasksWithin power
      (expand (.sort k o)) := by
  cases k with
  | zero =>
      simp [TasksWithin, expand]
  | succ k =>
      exact sort_children_within
        power k o h

theorem merge_expand_within
    (power k o : ℕ)
    (h : TaskWithin power
      (.merge k o)) :
    TasksWithin power
      (expand (.merge k o)) := by
  cases k with
  | zero =>
      simp [TasksWithin, expand]
  | succ k =>
      exact merge_children_within
        power k o h

theorem stepPending_within
    (power : ℕ) (tasks : List Task)
    (h : TasksWithin power tasks) :
    TasksWithin power (stepPending tasks) := by
  cases tasks with
  | nil =>
      simpa [stepPending, TasksWithin]
  | cons task tail =>
      have hHead : TaskWithin power task :=
        h task (by simp)
      have hTail : TasksWithin power tail := by
        intro t ht
        exact h t (by simp [ht])
      cases task with
      | sort k o =>
          simp only [stepPending]
          intro t ht
          rcases List.mem_append.mp ht with
            hChild | hTailMem
          · exact sort_expand_within
              power k o hHead t hChild
          · exact hTail t hTailMem
      | merge k o =>
          simp only [stepPending]
          intro t ht
          rcases List.mem_append.mp ht with
            hChild | hTailMem
          · exact merge_expand_within
              power k o hHead t hChild
          · exact hTail t hTailMem
      | compare k o =>
          simpa [stepPending] using hTail
      | cross k o =>
          simpa [stepPending] using hTail

theorem initial_within (K : ℕ) :
    TasksWithin (2 ^ Nat.clog 2 K)
      [Task.sort (Nat.clog 2 K) 0] := by
  intro task hmem
  simp only [List.mem_singleton] at hmem
  subst task
  simp [TaskWithin]

/-- Every endpoint and intermediate arithmetic value of a layer is
below `B` whenever its task interval lies below `power < B`. -/
theorem layer_bounds
    (B power level offset : ℕ)
    (hWithin : offset +
      2 ^ (level + 1) ≤ power)
    (hPowerB : power < B)
    (i : Fin (2 ^ level)) :
    offset + i.val < B ∧
      offset + i.val + 2 ^ level < B ∧
      2 * 2 ^ level < B ∧
      offset +
        (2 * 2 ^ level - 1 - i.val) < B := by
  have hi := i.isLt
  simp only [Nat.pow_succ] at hWithin
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- Every physical field of a task inside the power-of-two wire
range fits in the bounded RAM word. -/
theorem task_fields_bound
    (B power : ℕ) (task : Task)
    (hB : 3 < B)
    (hPowerB : power < B)
    (hWithin : TaskWithin power task) :
    taskTag task < B ∧
      taskLevel task < B ∧
      taskOffset task < B := by
  have hlevelPow (k : ℕ) : k ≤ 2 ^ k := by
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  cases task with
  | sort k o =>
      simp [taskTag, taskLevel,
        taskOffset, TaskWithin] at hWithin ⊢
      have hk := hlevelPow k
      omega
  | merge k o =>
      simp [taskTag, taskLevel,
        taskOffset, TaskWithin] at hWithin ⊢
      have hk := hlevelPow k
      omega
  | compare k o =>
      simp [taskTag, taskLevel,
        taskOffset, TaskWithin] at hWithin ⊢
      have hk := hlevelPow k
      have hp : 2 ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by decide)
          (by omega)
      omega
  | cross k o =>
      simp [taskTag, taskLevel,
        taskOffset, TaskWithin] at hWithin ⊢
      have hk := hlevelPow k
      have hp : 2 ^ k ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by decide)
          (by omega)
      omega

end StrongSpernerBitonicTaskBounds
end FairDivision.FE.Hardness
