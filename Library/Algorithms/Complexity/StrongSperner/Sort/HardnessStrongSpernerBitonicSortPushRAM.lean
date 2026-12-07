import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicMergePushRAM
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Physical expansion of one sort task

This fixed command reuses the three-child merge expansion, pops its
comparison child, and pushes the cross layer and two recursive sort
children. The physical stack then represents exactly the paper's
five-child sort expansion.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicSortPushRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackPushRAM
open StrongSpernerBitonicStackPopRAM
open StrongSpernerBitonicStackState
open StrongSpernerBitonicMergePushRAM

theorem expandSortTask_run
    (B capacity k o half : ℕ)
    (pending : List Task) (σ : Env)
    (hStack : StackArrays pending capacity σ)
    (hLevel : σ.vars "schedule.childLevel" = k)
    (hOffset : σ.vars "schedule.offset" = o)
    (hHalf : σ.vars "schedule.half" = half)
    (hHalfEq : half = 2 ^ k)
    (hB : 3 < B)
    (hkB : k < B)
    (hRightB : o + half < B)
    (hCapacity : pending.length + 5 ≤ capacity)
    (hSpB : pending.length + 5 < B) :
    ∃ τ, Run B expandSortTask σ τ 95 ∧
      StackArrays
        (expand (.sort (k + 1) o) ++ pending)
        capacity τ := by
  let compare := Task.compare k o
  let leftMerge := Task.merge k o
  let rightMerge := Task.merge k (o + half)
  let tail :=
    [leftMerge, rightMerge] ++ pending
  have hMerge :=
    expandMergeTask_run B capacity
      k o half pending σ hStack
      hLevel hOffset hHalf hHalfEq
      hB hkB hRightB
      (by omega) (by omega)
  obtain ⟨υ, rMerge, hStackMerge⟩ :=
    hMerge
  have hPendingMerge :
      expand (.merge (k + 1) o) ++
        pending = compare :: tail := by
    simp [expand, compare, tail,
      leftMerge, rightMerge, hHalfEq]
  have hStackυ : StackArrays
      (compare :: tail) capacity υ := by
    simpa [hPendingMerge] using
      hStackMerge
  have hSpPopB :
      (compare :: tail).length < B := by
    simp [compare, tail]
    omega
  have hPop :=
    popTask_stack_run B capacity
      compare tail υ hStackυ
      hSpPopB
      (by simp [compare, taskTag] <;> omega)
      (by simpa [compare, taskLevel]
        using hkB)
      (by simp [compare, taskOffset] <;>
        omega)
  let θ := poppedState υ
    (compare :: tail).length
    (taskTag compare)
    (taskLevel compare)
    (taskOffset compare)
  have rPop : Run B popTask υ θ 13 := by
    simpa [θ] using hPop.1
  have hStackθ : StackArrays tail
      capacity θ := by
    simpa [θ] using hPop.2
  have hLevelυ :
      υ.vars "schedule.childLevel" = k := by
    rw [rMerge.frame_var
      "schedule.childLevel" (by decide)]
    exact hLevel
  have hLevelθ :
      θ.vars "schedule.childLevel" = k := by
    simpa [θ, poppedState] using
      hLevelυ
  have hOffsetθ :
      θ.vars "schedule.offset" = o := by
    simp [θ, poppedState,
      compare, taskOffset]
  have hHalfυ :
      υ.vars "schedule.half" = half := by
    rw [rMerge.frame_var
      "schedule.half" (by decide)]
    exact hHalf
  have hHalfθ :
      θ.vars "schedule.half" = half := by
    simpa [θ, poppedState] using
      hHalfυ
  let cross := Task.cross k o
  let p₁ := cross :: tail
  let κ := pushedState θ tail.length
    (taskTag cross) (taskLevel cross)
    (taskOffset cross)
  have eCrossTag :
      (Expr.lit 3).evalB B θ =
        some (taskTag cross) := by
    simpa [cross, taskTag] using
      (evalB_lit (σ := θ) hB)
  have eCrossLevel :
      (Expr.var "schedule.childLevel").evalB B θ =
        some (taskLevel cross) := by
    simpa [cross, taskLevel, hLevelθ]
      using (evalB_var (B := B) (σ := θ)
        (x := "schedule.childLevel")
        (by simpa [hLevelθ] using hkB))
  have eCrossOffset :
      (Expr.var "schedule.offset").evalB B θ =
        some (taskOffset cross) := by
    simpa [cross, taskOffset, hOffsetθ]
      using (evalB_var (B := B) (σ := θ)
        (x := "schedule.offset")
        (by simpa [hOffsetθ] using
          (show o < B by omega)))
  have hCrossPush :=
    pushTask_stack_run B capacity
      tail cross
      (.lit 3)
      (.var "schedule.childLevel")
      (.var "schedule.offset")
      θ hStackθ
      (by simp [tail] <;> omega)
      (by simp [tail] <;> omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eCrossTag eCrossLevel
      eCrossOffset
  have rCross : Run B
      (pushTask (.lit 3)
        (.var "schedule.childLevel")
        (.var "schedule.offset"))
      θ κ 13 := by
    simpa [κ, cross, Expr.size]
      using hCrossPush.1
  have hStackκ : StackArrays p₁
      capacity κ := by
    simpa [p₁, κ] using
      hCrossPush.2
  have hLevelκ :
      κ.vars "schedule.childLevel" = k := by
    simpa [κ, pushedState] using
      hLevelθ
  have hOffsetκ :
      κ.vars "schedule.offset" = o := by
    simpa [κ, pushedState] using
      hOffsetθ
  have hHalfκ :
      κ.vars "schedule.half" = half := by
    simpa [κ, pushedState] using
      hHalfθ
  let rightSort := Task.sort k (o + half)
  let p₂ := rightSort :: p₁
  let lambdaState := pushedState κ p₁.length
    (taskTag rightSort)
    (taskLevel rightSort)
    (taskOffset rightSort)
  have eRightTag :
      (Expr.lit 0).evalB B κ =
        some (taskTag rightSort) := by
    simpa [rightSort, taskTag] using
      (evalB_lit (σ := κ) (by omega : 0 < B))
  have eRightLevel :
      (Expr.var "schedule.childLevel").evalB B κ =
        some (taskLevel rightSort) := by
    simpa [rightSort, taskLevel,
      hLevelκ] using
      (evalB_var (B := B) (σ := κ)
        (x := "schedule.childLevel")
        (by simpa [hLevelκ] using hkB))
  have eOffsetκ :
      (Expr.var "schedule.offset").evalB B κ =
        some o := by
    simpa only [hOffsetκ] using (evalB_var (B := B) (σ := κ)
      (x := "schedule.offset") (hOffsetκ.trans_lt (by omega : o < B)))
  have eHalfκ :
      (Expr.var "schedule.half").evalB B κ =
        some half := by
    simpa only [hHalfκ] using (evalB_var (B := B) (σ := κ)
      (x := "schedule.half") (hHalfκ.trans_lt (by omega : half < B)))
  have eRightOffset :
      (Expr.add (.var "schedule.offset")
        (.var "schedule.half")).evalB B κ =
          some (taskOffset rightSort) := by
    simpa [rightSort, taskOffset,
      Bop.apply_add] using
      (evalB_bin (op := .add) eOffsetκ eHalfκ hRightB)
  have hRightPush :=
    pushTask_stack_run B capacity
      p₁ rightSort
      (.lit 0)
      (.var "schedule.childLevel")
      (.add (.var "schedule.offset")
        (.var "schedule.half"))
      κ hStackκ
      (by simp [p₁, tail] <;> omega)
      (by simp [p₁, tail] <;> omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eRightTag eRightLevel
      eRightOffset
  have rRight : Run B
      (pushTask (.lit 0)
        (.var "schedule.childLevel")
        (.add (.var "schedule.offset")
          (.var "schedule.half")))
      κ lambdaState 15 := by
    simpa [lambdaState, rightSort, Expr.size]
      using hRightPush.1
  have hStackAfter : StackArrays p₂
      capacity lambdaState := by
    simpa [p₂, lambdaState] using
      hRightPush.2
  have hLevelAfter :
      lambdaState.vars "schedule.childLevel" = k := by
    simpa [lambdaState, pushedState] using
      hLevelκ
  have hOffsetAfter :
      lambdaState.vars "schedule.offset" = o := by
    simpa [lambdaState, pushedState] using
      hOffsetκ
  let leftSort := Task.sort k o
  let p₃ := leftSort :: p₂
  let τ := pushedState lambdaState p₂.length
    (taskTag leftSort)
    (taskLevel leftSort)
    (taskOffset leftSort)
  have eLeftTag :
      (Expr.lit 0).evalB B lambdaState =
        some (taskTag leftSort) := by
    simpa [leftSort, taskTag] using
      (evalB_lit (σ := lambdaState) (by omega : 0 < B))
  have eLeftLevel :
      (Expr.var "schedule.childLevel").evalB B lambdaState =
        some (taskLevel leftSort) := by
    simpa [leftSort, taskLevel,
      hLevelAfter] using
      (evalB_var (B := B) (σ := lambdaState)
        (x := "schedule.childLevel")
        (by simpa [hLevelAfter] using hkB))
  have eLeftOffset :
      (Expr.var "schedule.offset").evalB B lambdaState =
        some (taskOffset leftSort) := by
    simpa [leftSort, taskOffset,
      hOffsetAfter] using
      (evalB_var (B := B) (σ := lambdaState)
        (x := "schedule.offset")
        (by simpa [hOffsetAfter] using
          (show o < B by omega)))
  have hLeftPush :=
    pushTask_stack_run B capacity
      p₂ leftSort
      (.lit 0)
      (.var "schedule.childLevel")
      (.var "schedule.offset")
      lambdaState hStackAfter
      (by simp [p₂, p₁, tail] <;> omega)
      (by simp [p₂, p₁, tail] <;> omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eLeftTag eLeftLevel
      eLeftOffset
  have rLeft : Run B
      (pushTask (.lit 0)
        (.var "schedule.childLevel")
        (.var "schedule.offset"))
      lambdaState τ 13 := by
    simpa [τ, leftSort, Expr.size]
      using hLeftPush.1
  have hStackτ : StackArrays p₃
      capacity τ := by
    simpa [p₃, τ] using
      hLeftPush.2
  refine ⟨τ, ?_, ?_⟩
  · simpa [expandSortTask]
      using rMerge.seq
        (rPop.seq
          (rCross.seq
            (rRight.seq rLeft)))
  · have hPending :
        p₃ =
          expand (.sort (k + 1) o) ++
            pending := by
      simp [p₃, p₂, p₁, tail,
        cross, rightSort, leftSort,
        leftMerge, rightMerge,
        expand, hHalfEq]
    simpa [hPending] using hStackτ

end StrongSpernerBitonicSortPushRAM
end FairDivision.FE.Hardness
