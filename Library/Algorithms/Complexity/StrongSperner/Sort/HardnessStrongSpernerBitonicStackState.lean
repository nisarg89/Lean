import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackPrefix
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackPopRAM
import Mathlib.Tactic

/-!
# Exact three-column physical representation of the pending task stack

All three fixed-length stack arrays encode the same bottom-to-top
pending-task list. The push and pop state updates preserve that
representation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackState

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackPushRAM
open StrongSpernerBitonicStackPopRAM

def StackArrays
    (pending : List
      StrongSpernerBitonicTaskExpansion.Task)
    (capacity : ℕ) (σ : Env) : Prop :=
  σ.vars "schedule.sp" = pending.length ∧
    StackPrefix taskTag pending
      (σ.arrs "schedule.stack.tag") capacity ∧
    StackPrefix taskLevel pending
      (σ.arrs "schedule.stack.level") capacity ∧
    StackPrefix taskOffset pending
      (σ.arrs "schedule.stack.offset") capacity

theorem initial_stackArrays
    (capacity : ℕ) (σ : Env)
    (hsp : σ.vars "schedule.sp" = 0)
    (hTag :
      (σ.arrs "schedule.stack.tag").length =
        capacity)
    (hLevel :
      (σ.arrs "schedule.stack.level").length =
        capacity)
    (hOffset :
      (σ.arrs "schedule.stack.offset").length =
        capacity) :
    StackArrays [] capacity σ := by
  exact ⟨hsp,
    stackPrefix_empty taskTag _ _ hTag,
    stackPrefix_empty taskLevel _ _ hLevel,
    stackPrefix_empty taskOffset _ _ hOffset⟩

theorem pushedState_stackArrays
    (capacity : ℕ)
    (pending : List
      StrongSpernerBitonicTaskExpansion.Task)
    (child :
      StrongSpernerBitonicTaskExpansion.Task)
    (σ : Env)
    (hStack : StackArrays pending
      capacity σ)
    (hSlot : pending.length < capacity) :
    StackArrays (child :: pending) capacity
      (pushedState σ pending.length
        (taskTag child) (taskLevel child)
        (taskOffset child)) := by
  rcases hStack with
    ⟨hSp, hTag, hLevel, hOffset⟩
  have hTagPush :=
    stackPrefix_push taskTag pending child
      (σ.arrs "schedule.stack.tag")
      capacity hTag hSlot
  have hLevelPush :=
    stackPrefix_push taskLevel pending child
      (σ.arrs "schedule.stack.level")
      capacity hLevel hSlot
  have hOffsetPush :=
    stackPrefix_push taskOffset pending child
      (σ.arrs "schedule.stack.offset")
      capacity hOffset hSlot
  refine ⟨by simp [pushedState],
    ?_, ?_, ?_⟩
  · simpa [pushedState, Env.setArr,
      Env.setVar] using hTagPush
  · simpa [pushedState, Env.setArr,
      Env.setVar] using hLevelPush
  · simpa [pushedState, Env.setArr,
      Env.setVar] using hOffsetPush

theorem poppedState_stackArrays
    (capacity : ℕ)
    (head :
      StrongSpernerBitonicTaskExpansion.Task)
    (tail : List
      StrongSpernerBitonicTaskExpansion.Task)
    (σ : Env)
    (hStack : StackArrays
      (head :: tail) capacity σ) :
    StackArrays tail capacity
      (poppedState σ (head :: tail).length
        (taskTag head) (taskLevel head)
        (taskOffset head)) := by
  rcases hStack with
    ⟨hSp, hTag, hLevel, hOffset⟩
  have hTagTail :=
    stackPrefix_pop taskTag head tail
      (σ.arrs "schedule.stack.tag")
      capacity hTag
  have hLevelTail :=
    stackPrefix_pop taskLevel head tail
      (σ.arrs "schedule.stack.level")
      capacity hLevel
  have hOffsetTail :=
    stackPrefix_pop taskOffset head tail
      (σ.arrs "schedule.stack.offset")
      capacity hOffset
  refine ⟨by simp [poppedState],
    ?_, ?_, ?_⟩
  · simpa [poppedState, Env.setVar]
      using hTagTail
  · simpa [poppedState, Env.setVar]
      using hLevelTail
  · simpa [poppedState, Env.setVar]
      using hOffsetTail

/-- Three exact top-cell reads for the costed `popTask` command. -/
theorem stackArrays_top_cells
    (capacity : ℕ)
    (head :
      StrongSpernerBitonicTaskExpansion.Task)
    (tail : List
      StrongSpernerBitonicTaskExpansion.Task)
    (σ : Env)
    (hStack : StackArrays
      (head :: tail) capacity σ) :
    (σ.arrs "schedule.stack.tag")[tail.length]? =
        some (taskTag head) ∧
      (σ.arrs "schedule.stack.level")[tail.length]? =
        some (taskLevel head) ∧
      (σ.arrs "schedule.stack.offset")[tail.length]? =
        some (taskOffset head) := by
  rcases hStack with
    ⟨_, hTag, hLevel, hOffset⟩
  have hTagTop :
      ∃ ht : tail.length < (σ.arrs "schedule.stack.tag").length,
        (σ.arrs "schedule.stack.tag")[tail.length]'ht = taskTag head :=
    stackPrefix_top taskTag head tail
      (σ.arrs "schedule.stack.tag")
      capacity hTag
  have hLevelTop :
      ∃ hl : tail.length < (σ.arrs "schedule.stack.level").length,
        (σ.arrs "schedule.stack.level")[tail.length]'hl = taskLevel head :=
    stackPrefix_top taskLevel head tail
      (σ.arrs "schedule.stack.level")
      capacity hLevel
  have hOffsetTop :
      ∃ ho : tail.length < (σ.arrs "schedule.stack.offset").length,
        (σ.arrs "schedule.stack.offset")[tail.length]'ho = taskOffset head :=
    stackPrefix_top taskOffset head tail
      (σ.arrs "schedule.stack.offset")
      capacity hOffset
  rcases hTagTop with ⟨ht, htv⟩
  rcases hLevelTop with ⟨hl, hlv⟩
  rcases hOffsetTop with ⟨ho, hov⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem ht]
    exact congrArg some htv
  · rw [List.getElem?_eq_getElem hl]
    exact congrArg some hlv
  · rw [List.getElem?_eq_getElem ho]
    exact congrArg some hov

/-- One complete bounded push into the encoded task stack. -/
theorem pushTask_stack_run
    (B capacity : ℕ)
    (pending : List
      StrongSpernerBitonicTaskExpansion.Task)
    (child :
      StrongSpernerBitonicTaskExpansion.Task)
    (tagExpr levelExpr offsetExpr : Expr)
    (σ : Env)
    (hStack : StackArrays pending
      capacity σ)
    (hSlot : pending.length < capacity)
    (hSpNextB : pending.length + 1 < B)
    (hTagScalar : ScalarOnly tagExpr)
    (hLevelScalar : ScalarOnly levelExpr)
    (hOffsetScalar : ScalarOnly offsetExpr)
    (eTag : tagExpr.evalB B σ =
      some (taskTag child))
    (eLevel : levelExpr.evalB B σ =
      some (taskLevel child))
    (eOffset : offsetExpr.evalB B σ =
      some (taskOffset child)) :
    let τ := pushedState σ pending.length
      (taskTag child) (taskLevel child)
      (taskOffset child)
    Run B (StrongSpernerBitonicStackRAM.pushTask
      tagExpr levelExpr offsetExpr)
      σ τ
      (10 + tagExpr.size +
        levelExpr.size + offsetExpr.size) ∧
      StackArrays (child :: pending)
        capacity τ := by
  dsimp
  rcases hStack with
    ⟨hSp, hTag, hLevel, hOffset⟩
  have hPush :=
    pushTask_run B pending.length
      (taskTag child) (taskLevel child)
      (taskOffset child)
      tagExpr levelExpr offsetExpr σ
      hTagScalar hLevelScalar hOffsetScalar
      hSp hSpNextB
      (by have h := hTag.1; omega)
      (by have h := hLevel.1; omega)
      (by have h := hOffset.1; omega)
      eTag eLevel eOffset
  exact ⟨hPush,
    pushedState_stackArrays capacity
      pending child σ
      ⟨hSp, hTag, hLevel, hOffset⟩
      hSlot⟩

/-- One complete bounded pop from the encoded task stack. -/
theorem popTask_stack_run
    (B capacity : ℕ)
    (head :
      StrongSpernerBitonicTaskExpansion.Task)
    (tail : List
      StrongSpernerBitonicTaskExpansion.Task)
    (σ : Env)
    (hStack : StackArrays
      (head :: tail) capacity σ)
    (hSpB : (head :: tail).length < B)
    (hTagB : taskTag head < B)
    (hLevelB : taskLevel head < B)
    (hOffsetB : taskOffset head < B) :
    let τ := poppedState σ
      (head :: tail).length
      (taskTag head) (taskLevel head)
      (taskOffset head)
    Run B StrongSpernerBitonicStackRAM.popTask
      σ τ 13 ∧
      StackArrays tail capacity τ := by
  dsimp
  obtain ⟨hTopTag, hTopLevel,
    hTopOffset⟩ :=
    stackArrays_top_cells capacity
      head tail σ hStack
  have hSp := hStack.1
  have hRun :=
    popTask_run B (head :: tail).length
      (taskTag head) (taskLevel head)
      (taskOffset head) σ hSp
      (by simp) hSpB
      (by simpa using hTopTag)
      (by simpa using hTopLevel)
      (by simpa using hTopOffset)
      hTagB hLevelB hOffsetB
  exact ⟨hRun,
    poppedState_stackArrays capacity
      head tail σ hStack⟩

end StrongSpernerBitonicStackState
end FairDivision.FE.Hardness
