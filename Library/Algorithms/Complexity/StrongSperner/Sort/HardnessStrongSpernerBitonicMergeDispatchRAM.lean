import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicMergePushRAM
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Physical dispatch of a positive-level merge task

After the outer stack pop, the dispatcher computes the child level and
half-width and invokes the costed three-child expansion. This theorem
includes the actual condition tests of `processTask`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicMergeDispatchRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicStackState
open StrongSpernerBitonicMergePushRAM

theorem processPositiveMerge_run
    (B capacity k o : ℕ)
    (pending : List Task) (σ : Env)
    (hStack : StackArrays pending capacity σ)
    (hTag : σ.vars "schedule.tag" = 1)
    (hLevel : σ.vars "schedule.level" = k + 1)
    (hOffset : σ.vars "schedule.offset" = o)
    (hB : 3 < B)
    (hLevelB : k + 1 < B)
    (hRightB : o + 2 ^ k < B)
    (hCapacity : pending.length + 3 ≤ capacity)
    (hSpB : pending.length + 3 < B) :
    ∃ τ, Run B processTask σ τ 61 ∧
      StackArrays
        (expand (.merge (k + 1) o) ++ pending)
        capacity τ ∧
      τ.vars "schedule.out" = σ.vars "schedule.out" ∧
      τ.arrs "sorter.schedule.low" = σ.arrs "sorter.schedule.low" ∧
      τ.arrs "sorter.schedule.high" = σ.arrs "sorter.schedule.high" := by
  have eTag :
      (Expr.var "schedule.tag").evalB B σ =
        some 1 := by
    simpa [hTag] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.tag")
        (by simpa [hTag] using
          (show 1 < B by omega)))
  have eTwo :
      (Expr.lit 2).evalB B σ =
        some 2 := evalB_lit (by omega)
  have cOuter :
      (Cond.lt (.var "schedule.tag")
        (.lit 2)).evalB B σ =
          some true := by
    simpa using evalB_condLt eTag eTwo
  have eLevel :
      (Expr.var "schedule.level").evalB B σ =
        some (k + 1) := by
    simpa [hLevel] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.level")
        (by simpa [hLevel] using
          hLevelB))
  have eZero :
      (Expr.lit 0).evalB B σ =
        some 0 := evalB_lit (by omega)
  have cNonzero :
      (Cond.eq (.var "schedule.level")
        (.lit 0)).evalB B σ =
          some false := by
    simpa using evalB_condEq eLevel eZero
  have eOne :
      (Expr.lit 1).evalB B σ =
        some 1 := evalB_lit (by omega)
  have eChild :
      (Expr.sub (.var "schedule.level")
        (.lit 1)).evalB B σ =
          some k := by
    simpa only [Bop.apply_sub,
      Nat.add_sub_cancel_right] using
      (evalB_bin (op := .sub) eLevel eOne
        (by omega : (k + 1) - 1 < B))
  let σ₁ := σ.setVar
    "schedule.childLevel" k
  have rChild : Run B
      (.assign "schedule.childLevel"
        (.sub (.var "schedule.level")
          (.lit 1)))
      σ σ₁ 4 := by
    simpa [σ₁, Expr.size] using
      (Run.assign eChild)
  have eOne₁ :
      (Expr.lit 1).evalB B σ₁ =
        some 1 := evalB_lit (by omega)
  have eK :
      (Expr.var "schedule.childLevel").evalB B σ₁ =
        some k := by
    apply evalB_var
    simpa [σ₁] using
      (show k < B by omega)
  have eHalf :
      (Expr.shiftl (.lit 1)
        (.var "schedule.childLevel")).evalB B σ₁ =
          some (2 ^ k) := by
    simpa only [Bop.apply_shiftl,
      one_mul] using
      (evalB_bin (op := .shiftl) eOne₁ eK
        (by omega : 1 * 2 ^ k < B))
  let σ₂ := σ₁.setVar
    "schedule.half" (2 ^ k)
  have rHalf : Run B
      (.assign "schedule.half"
        (.shiftl (.lit 1)
          (.var "schedule.childLevel")))
      σ₁ σ₂ 4 := by
    simpa [σ₂, Expr.size] using
      (Run.assign eHalf)
  have cTagNonzero :
      (Cond.eq (.var "schedule.tag")
        (.lit 0)).evalB B σ₂ =
          some false := by
    have eTag₂ :
        (Expr.var "schedule.tag").evalB B σ₂ =
          some 1 := by
      simpa [σ₂, σ₁] using eTag
    have eZero₂ :
        (Expr.lit 0).evalB B σ₂ =
          some 0 := evalB_lit (by omega)
    simpa using evalB_condEq eTag₂ eZero₂
  have hStack₂ : StackArrays pending
      capacity σ₂ := by
    simpa [σ₂, σ₁, StackArrays]
      using hStack
  have hChild₂ :
      σ₂.vars "schedule.childLevel" = k := by
    simp [σ₂, σ₁]
  have hOffset₂ :
      σ₂.vars "schedule.offset" = o := by
    simpa [σ₂, σ₁] using hOffset
  have hHalf₂ :
      σ₂.vars "schedule.half" = 2 ^ k := by
    simp [σ₂]
  obtain ⟨τ, rExpand,
    hStackτ⟩ :=
    expandMergeTask_run B capacity
      k o (2 ^ k) pending σ₂
      hStack₂ hChild₂ hOffset₂
      hHalf₂ rfl hB
      (by omega) hRightB
      hCapacity hSpB
  have rDispatch : Run B
      (.ite (.eq (.var "schedule.tag")
          (.lit 0))
        expandSortTask expandMergeTask)
      σ₂ τ 45 := by
    simpa [Cond.size, Expr.size] using
      Run.ite_false cTagNonzero rExpand
  have rInner : Run B
      (.ite (.eq (.var "schedule.level")
          (.lit 0))
        .skip
        (.seq (.assign "schedule.childLevel"
            (.sub (.var "schedule.level")
              (.lit 1)))
          (.seq (.assign "schedule.half"
              (.shiftl (.lit 1)
                (.var "schedule.childLevel")))
            (.ite (.eq (.var "schedule.tag")
                (.lit 0))
              expandSortTask expandMergeTask))))
      σ τ 57 := by
    simpa [Cond.size, Expr.size]
      using Run.ite_false cNonzero
        (rChild.seq (rHalf.seq rDispatch))
  have rSelected := rChild.seq (rHalf.seq rExpand)
  refine ⟨τ, ?_, hStackτ, Run.frame_var rSelected "schedule.out" (by decide),
    Run.frame_arr rSelected "sorter.schedule.low" (by decide),
    Run.frame_arr rSelected "sorter.schedule.high" (by decide)⟩
  simpa [processTask, Cond.size, Expr.size] using Run.ite_true cOuter rInner

end StrongSpernerBitonicMergeDispatchRAM
end FairDivision.FE.Hardness
