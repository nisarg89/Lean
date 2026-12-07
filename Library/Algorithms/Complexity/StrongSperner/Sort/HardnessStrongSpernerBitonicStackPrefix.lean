import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicTaskExpansion
import Mathlib.Tactic

/-!
# Bottom-to-top array representation of pending comparator tasks

The RAM stack stores pending tasks in reverse list order. The next
free cell is exactly the current pending-list length. These pure
prefix facts support the physical push and pop simulations. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackPrefix

open StrongSpernerBitonicTaskExpansion

def taskTag : Task → ℕ
  | .sort _ _ => 0
  | .merge _ _ => 1
  | .compare _ _ => 2
  | .cross _ _ => 3

def taskLevel : Task → ℕ
  | .sort k _ => k
  | .merge k _ => k
  | .compare k _ => k
  | .cross k _ => k

def taskOffset : Task → ℕ
  | .sort _ o => o
  | .merge _ o => o
  | .compare _ o => o
  | .cross _ o => o

def StackPrefix
    (field : Task → ℕ)
    (pending : List Task)
    (arr : List ℕ) (capacity : ℕ) : Prop :=
  arr.length = capacity ∧
    arr.take pending.length =
      pending.reverse.map field

theorem take_set_at_end
    {α : Type*} (xs : List α)
    (n : ℕ) (value : α)
    (hn : n < xs.length) :
    (xs.set n value).take (n + 1) =
      xs.take n ++ [value] := by
  induction xs generalizing n with
  | nil =>
      simp at hn
  | cons x xs ih =>
      cases n with
      | zero =>
          simp
      | succ n =>
          have hn' : n < xs.length := by
            simp at hn
            omega
          simpa [List.set, List.take]
            using congrArg (List.cons x)
              (ih n hn')

theorem stackPrefix_push
    (field : Task → ℕ)
    (pending : List Task)
    (child : Task)
    (arr : List ℕ) (capacity : ℕ)
    (hPrefix : StackPrefix field
      pending arr capacity)
    (hSlot : pending.length < capacity) :
    StackPrefix field (child :: pending)
      (arr.set pending.length (field child))
      capacity := by
  rcases hPrefix with ⟨hlen, htake⟩
  have hslotArr : pending.length < arr.length := by
    omega
  refine ⟨by simpa using hlen, ?_⟩
  rw [List.length_cons,
    take_set_at_end arr pending.length
      (field child) hslotArr,
    htake]
  simp [List.reverse_cons,
    List.map_append]

theorem stackPrefix_empty
    (field : Task → ℕ)
    (arr : List ℕ) (capacity : ℕ)
    (hlen : arr.length = capacity) :
    StackPrefix field [] arr capacity := by
  simp [StackPrefix, hlen]

/-- A pop only decrements the stack pointer; the unchanged arrays
still represent the pending tail. -/
theorem stackPrefix_pop
    (field : Task → ℕ)
    (head : Task) (tail : List Task)
    (arr : List ℕ) (capacity : ℕ)
    (hPrefix : StackPrefix field
      (head :: tail) arr capacity) :
    StackPrefix field tail arr capacity := by
  rcases hPrefix with ⟨hlen, htake⟩
  refine ⟨hlen, ?_⟩
  have hshort :=
    congrArg (List.take tail.length) htake
  simpa [List.reverse_cons,
    List.map_append, List.take_take]
    using hshort

/-- Popping a nonempty stack reads the last occupied array cell,
which is the head of the semantic pending list. -/
theorem stackPrefix_top
    (field : Task → ℕ)
    (head : Task) (tail : List Task)
    (arr : List ℕ) (capacity : ℕ)
    (hPrefix : StackPrefix field
      (head :: tail) arr capacity) :
    ∃ hindex : tail.length < arr.length,
      arr[tail.length] = field head := by
  rcases hPrefix with ⟨hlen, htake⟩
  have htakeLength :
      (arr.take (tail.length + 1)).length =
        tail.length + 1 := by
    rw [show (head :: tail).length =
        tail.length + 1 by simp] at htake
    rw [htake]
    simp
  have hindex : tail.length < arr.length := by
    simp only [List.length_take] at htakeLength
    omega
  refine ⟨hindex, ?_⟩
  have hcell :
      (arr.take (tail.length + 1))[tail.length] = field head := by
    rw [show (head :: tail).length =
        tail.length + 1 by simp] at htake
    have optional := congrArg (fun xs : List _ => xs[tail.length]?) htake
    simp [List.reverse_cons, List.map_append] at optional
    rw [List.getElem?_eq_getElem hindex] at optional
    simpa using optional
  simpa using hcell

end StrongSpernerBitonicStackPrefix
end FairDivision.FE.Hardness
