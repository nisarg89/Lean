import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackState
import Mathlib.Tactic

/-!
# Physical expansion of one merge task

The fixed command pushes the right merge, left merge, and comparison
layer in reverse order. Three costed stack pushes leave exactly the
semantic pending list `expand (.merge (k+1) o) ++ pending`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicMergePushRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicTaskExpansion
open StrongSpernerBitonicStackRAM
open StrongSpernerBitonicStackPrefix
open StrongSpernerBitonicStackPushRAM
open StrongSpernerBitonicStackState

theorem expandMergeTask_run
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
    (hCapacity : pending.length + 3 ≤ capacity)
    (hSpB : pending.length + 3 < B) :
    ∃ τ, Run B expandMergeTask σ τ 41 ∧
      StackArrays
        (expand (.merge (k + 1) o) ++ pending)
        capacity τ := by
  let right := Task.merge k (o + half)
  let p₁ := right :: pending
  let σ₁ := pushedState σ pending.length
    (taskTag right) (taskLevel right)
    (taskOffset right)
  have eRightTag :
      (Expr.lit 1).evalB B σ =
        some (taskTag right) := by
    simpa [right, taskTag] using
      (evalB_lit (σ := σ) (by omega : 1 < B))
  have eRightLevel :
      (Expr.var "schedule.childLevel").evalB B σ =
        some (taskLevel right) := by
    simpa [right, taskLevel, hLevel]
      using (evalB_var (B := B) (σ := σ)
        (x := "schedule.childLevel")
        (by simpa [hLevel] using hkB))
  have eOffset :
      (Expr.var "schedule.offset").evalB B σ =
        some o := by
    exact evalB_var_iff.mpr ⟨hOffset.symm, by rw [hOffset]; omega⟩
  have eHalf :
      (Expr.var "schedule.half").evalB B σ =
        some half := by
    exact evalB_var_iff.mpr ⟨hHalf.symm, by rw [hHalf]; omega⟩
  have eRightOffset :
      (Expr.add (.var "schedule.offset")
        (.var "schedule.half")).evalB B σ =
          some (taskOffset right) := by
    simpa only [Expr.add_def, right, taskOffset, Bop.apply_add] using
      (evalB_bin (op := .add) eOffset eHalf
        (by simpa only [Bop.apply_add] using hRightB))
  have hPush₁ :=
    pushTask_stack_run B capacity
      pending right
      (.lit 1)
      (.var "schedule.childLevel")
      (.add (.var "schedule.offset")
        (.var "schedule.half"))
      σ hStack
      (by omega)
      (by omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eRightTag eRightLevel eRightOffset
  have r₁ : Run B
      (pushTask (.lit 1)
        (.var "schedule.childLevel")
        (.add (.var "schedule.offset")
          (.var "schedule.half")))
      σ σ₁ 15 := by
    simpa [σ₁, right, Expr.size]
      using hPush₁.1
  have hStack₁ : StackArrays p₁
      capacity σ₁ := by
    simpa [p₁, σ₁] using hPush₁.2
  have hLevel₁ :
      σ₁.vars "schedule.childLevel" = k := by
    simpa [σ₁, pushedState] using
      hLevel
  have hOffset₁ :
      σ₁.vars "schedule.offset" = o := by
    simpa [σ₁, pushedState] using
      hOffset
  let left := Task.merge k o
  let p₂ := left :: p₁
  let σ₂ := pushedState σ₁ p₁.length
    (taskTag left) (taskLevel left)
    (taskOffset left)
  have eLeftTag :
      (Expr.lit 1).evalB B σ₁ =
        some (taskTag left) := by
    simpa [left, taskTag] using
      (evalB_lit (σ := σ₁) (by omega : 1 < B))
  have eLeftLevel :
      (Expr.var "schedule.childLevel").evalB B σ₁ =
        some (taskLevel left) := by
    simpa [left, taskLevel, hLevel₁]
      using (evalB_var (B := B) (σ := σ₁)
        (x := "schedule.childLevel")
        (by simpa [hLevel₁] using hkB))
  have eLeftOffset :
      (Expr.var "schedule.offset").evalB B σ₁ =
        some (taskOffset left) := by
    simpa [left, taskOffset, hOffset₁]
      using (evalB_var (B := B) (σ := σ₁)
        (x := "schedule.offset")
        (by simpa [hOffset₁] using
          (show o < B by omega)))
  have hPush₂ :=
    pushTask_stack_run B capacity
      p₁ left
      (.lit 1)
      (.var "schedule.childLevel")
      (.var "schedule.offset")
      σ₁ hStack₁
      (by simp [p₁] <;> omega)
      (by simp [p₁] <;> omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eLeftTag eLeftLevel eLeftOffset
  have r₂ : Run B
      (pushTask (.lit 1)
        (.var "schedule.childLevel")
        (.var "schedule.offset"))
      σ₁ σ₂ 13 := by
    simpa [σ₂, left, Expr.size]
      using hPush₂.1
  have hStack₂ : StackArrays p₂
      capacity σ₂ := by
    simpa [p₂, σ₂] using hPush₂.2
  have hLevel₂ :
      σ₂.vars "schedule.childLevel" = k := by
    simpa [σ₂, pushedState] using
      hLevel₁
  have hOffset₂ :
      σ₂.vars "schedule.offset" = o := by
    simpa [σ₂, pushedState] using
      hOffset₁
  let compare := Task.compare k o
  let p₃ := compare :: p₂
  let τ := pushedState σ₂ p₂.length
    (taskTag compare) (taskLevel compare)
    (taskOffset compare)
  have eCompareTag :
      (Expr.lit 2).evalB B σ₂ =
        some (taskTag compare) := by
    simpa [compare, taskTag] using
      (evalB_lit (σ := σ₂) (by omega : 2 < B))
  have eCompareLevel :
      (Expr.var "schedule.childLevel").evalB B σ₂ =
        some (taskLevel compare) := by
    simpa [compare, taskLevel, hLevel₂]
      using (evalB_var (B := B) (σ := σ₂)
        (x := "schedule.childLevel")
        (by simpa [hLevel₂] using hkB))
  have eCompareOffset :
      (Expr.var "schedule.offset").evalB B σ₂ =
        some (taskOffset compare) := by
    simpa [compare, taskOffset, hOffset₂]
      using (evalB_var (B := B) (σ := σ₂)
        (x := "schedule.offset")
        (by simpa [hOffset₂] using
          (show o < B by omega)))
  have hPush₃ :=
    pushTask_stack_run B capacity
      p₂ compare
      (.lit 2)
      (.var "schedule.childLevel")
      (.var "schedule.offset")
      σ₂ hStack₂
      (by simp [p₂, p₁] <;> omega)
      (by simp [p₂, p₁] <;> omega)
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      (by simp [ScalarOnly])
      eCompareTag eCompareLevel
      eCompareOffset
  have r₃ : Run B
      (pushTask (.lit 2)
        (.var "schedule.childLevel")
        (.var "schedule.offset"))
      σ₂ τ 13 := by
    simpa [τ, compare, Expr.size]
      using hPush₃.1
  have hStack₃ : StackArrays p₃
      capacity τ := by
    simpa [p₃, τ] using hPush₃.2
  have hcommand : expandMergeTask =
      .seq (pushTask (.lit 1) (.var "schedule.childLevel")
        (.add (.var "schedule.offset") (.var "schedule.half")))
        (.seq (pushTask (.lit 1) (.var "schedule.childLevel") (.var "schedule.offset"))
          (pushTask (.lit 2) (.var "schedule.childLevel") (.var "schedule.offset"))) := by
    rfl
  refine ⟨τ, ?_, ?_⟩
  · rw [hcommand]
    exact r₁.seq (r₂.seq r₃)
  · have hPending :
        p₃ =
          expand (.merge (k + 1) o) ++
            pending := by
      simp [p₃, p₂, p₁, right,
        left, compare, expand,
        hHalfEq]
    simpa [hPending] using hStack₃

end StrongSpernerBitonicMergePushRAM
end FairDivision.FE.Hardness
