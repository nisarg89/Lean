import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackState
import Mathlib.Tactic

/-!
# Uniqueness of the physical pending task list

The three aligned stack columns uniquely determine each task in the
active prefix. This permits the counted loop to relate its numeric
fuel register to the semantic node count without a ghost choice.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackUnique

open Lax808846Proofs.Imp
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackState

theorem task_eq_of_fields
    (x y : Task)
    (hTag : taskTag x = taskTag y)
    (hLevel : taskLevel x = taskLevel y)
    (hOffset : taskOffset x = taskOffset y) :
    x = y := by
  cases x <;> cases y <;>
    simp [taskTag, taskLevel, taskOffset] at * <;>
      exact ⟨hLevel, hOffset⟩

theorem list_eq_of_fields
    (xs ys : List Task)
    (hLength : xs.length = ys.length)
    (hTag : xs.map taskTag = ys.map taskTag)
    (hLevel : xs.map taskLevel = ys.map taskLevel)
    (hOffset : xs.map taskOffset = ys.map taskOffset) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at hLength
  | cons x xs ih =>
      cases ys with
      | nil => simp at hLength
      | cons y ys =>
          simp only [List.map_cons,
            List.cons.injEq] at hTag hLevel hOffset
          have hXY : x = y :=
            task_eq_of_fields x y
              hTag.1 hLevel.1 hOffset.1
          subst y
          have hTailLength : xs.length = ys.length := by
            simpa using hLength
          congr
          exact ih ys hTailLength
            hTag.2 hLevel.2 hOffset.2

/-- Two semantic pending lists represented by the same three active
RAM stack columns coincide. -/
theorem stackArrays_unique
    (capacity : ℕ) (σ : Env)
    (xs ys : List Task)
    (hx : StackArrays xs capacity σ)
    (hy : StackArrays ys capacity σ) :
    xs = ys := by
  have hLength : xs.length = ys.length := by
    have hxSp := hx.1
    have hySp := hy.1
    omega
  have hTag : xs.reverse.map taskTag =
      ys.reverse.map taskTag := by
    calc
      xs.reverse.map taskTag =
          (σ.arrs "schedule.stack.tag").take xs.length :=
        hx.2.1.2.symm
      _ = (σ.arrs "schedule.stack.tag").take ys.length := by
        rw [hLength]
      _ = ys.reverse.map taskTag := hy.2.1.2
  have hLevel : xs.reverse.map taskLevel =
      ys.reverse.map taskLevel := by
    calc
      xs.reverse.map taskLevel =
          (σ.arrs "schedule.stack.level").take xs.length :=
        hx.2.2.1.2.symm
      _ = (σ.arrs "schedule.stack.level").take ys.length := by
        rw [hLength]
      _ = ys.reverse.map taskLevel := hy.2.2.1.2
  have hOffset : xs.reverse.map taskOffset =
      ys.reverse.map taskOffset := by
    calc
      xs.reverse.map taskOffset =
          (σ.arrs "schedule.stack.offset").take xs.length :=
        hx.2.2.2.2.symm
      _ = (σ.arrs "schedule.stack.offset").take ys.length := by
        rw [hLength]
      _ = ys.reverse.map taskOffset := hy.2.2.2.2
  have hRev := list_eq_of_fields
    xs.reverse ys.reverse
    (by simpa [hLength])
    hTag hLevel hOffset
  have h := congrArg List.reverse hRev
  simpa using h

end StrongSpernerBitonicStackUnique
end FairDivision.FE.Hardness
