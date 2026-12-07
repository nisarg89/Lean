import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackPushRAM
import Mathlib.Tactic

/-!
# Physical bounded execution of one bitonic task-stack pop

The top record is read from three separate arrays after decrementing
the stack pointer. This exact thirteen-step run is the local read
lemma for the outer schedule-generator loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackPopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM

def poppedState
    (σ : Env) (sp tag level offset : ℕ) : Env :=
  ((((σ.setVar "schedule.sp" (sp - 1)).setVar
      "schedule.tag" tag).setVar
      "schedule.level" level).setVar
      "schedule.offset" offset)

theorem popTask_run
    (B sp tag level offset : ℕ)
    (σ : Env)
    (hsp : σ.vars "schedule.sp" = sp)
    (hspPos : 0 < sp)
    (hspB : sp < B)
    (hTag :
      (σ.arrs "schedule.stack.tag")[sp - 1]? =
        some tag)
    (hLevel :
      (σ.arrs "schedule.stack.level")[sp - 1]? =
        some level)
    (hOffset :
      (σ.arrs "schedule.stack.offset")[sp - 1]? =
        some offset)
    (hTagB : tag < B)
    (hLevelB : level < B)
    (hOffsetB : offset < B) :
    Run B popTask σ
      (poppedState σ sp tag level offset) 13 := by
  have eSp :
      (Expr.var "schedule.sp").evalB B σ =
        some sp := by
    simpa [hsp] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.sp")
        (by simpa [hsp] using hspB))
  have eOne :
      (Expr.lit 1).evalB B σ =
        some 1 := evalB_lit (by omega)
  have ePred :
      (Expr.sub (.var "schedule.sp")
        (.lit 1)).evalB B σ =
          some (sp - 1) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) eSp eOne
        (by simpa only [Bop.apply_sub] using
          (show sp - 1 < B by omega)))
  let σ₁ := σ.setVar "schedule.sp" (sp - 1)
  have rPred : Run B
      (.assign "schedule.sp"
        (.sub (.var "schedule.sp")
          (.lit 1)))
      σ σ₁ 4 := by
    simpa [σ₁, Expr.size] using
      (Run.assign ePred)
  have eTop₁ :
      (Expr.var "schedule.sp").evalB B σ₁ =
        some (sp - 1) := by
    apply evalB_var
    simpa [σ₁] using
      (show sp - 1 < B by omega)
  have eTag :
      (Expr.get "schedule.stack.tag"
        (.var "schedule.sp")).evalB B σ₁ =
          some tag := by
    apply evalB_get eTop₁
    · simpa [σ₁] using hTag
    · exact hTagB
  let σ₂ := σ₁.setVar "schedule.tag" tag
  have rTag : Run B
      (.assign "schedule.tag"
        (.get "schedule.stack.tag"
          (.var "schedule.sp")))
      σ₁ σ₂ 3 := by
    simpa [σ₂, Expr.size] using
      (Run.assign eTag)
  have eTop₂ :
      (Expr.var "schedule.sp").evalB B σ₂ =
        some (sp - 1) := by
    simpa [σ₂] using eTop₁
  have eLevel :
      (Expr.get "schedule.stack.level"
        (.var "schedule.sp")).evalB B σ₂ =
          some level := by
    apply evalB_get eTop₂
    · simpa [σ₂, σ₁] using hLevel
    · exact hLevelB
  let σ₃ := σ₂.setVar "schedule.level" level
  have rLevel : Run B
      (.assign "schedule.level"
        (.get "schedule.stack.level"
          (.var "schedule.sp")))
      σ₂ σ₃ 3 := by
    simpa [σ₃, Expr.size] using
      (Run.assign eLevel)
  have eTop₃ :
      (Expr.var "schedule.sp").evalB B σ₃ =
        some (sp - 1) := by
    simpa [σ₃] using eTop₂
  have eOffset :
      (Expr.get "schedule.stack.offset"
        (.var "schedule.sp")).evalB B σ₃ =
          some offset := by
    apply evalB_get eTop₃
    · simpa [σ₃, σ₂, σ₁] using
        hOffset
    · exact hOffsetB
  let τ := σ₃.setVar
    "schedule.offset" offset
  have rOffset : Run B
      (.assign "schedule.offset"
        (.get "schedule.stack.offset"
          (.var "schedule.sp")))
      σ₃ τ 3 := by
    simpa [τ, Expr.size] using
      (Run.assign eOffset)
  have hcommand : popTask =
      .seq (.assign "schedule.sp"
        (.sub (.var "schedule.sp") (.lit 1)))
        (.seq (.assign "schedule.tag"
          (.get "schedule.stack.tag" (.var "schedule.sp")))
          (.seq (.assign "schedule.level"
            (.get "schedule.stack.level" (.var "schedule.sp")))
            (.assign "schedule.offset"
              (.get "schedule.stack.offset" (.var "schedule.sp"))))) := rfl
  rw [hcommand]
  simpa [poppedState, σ₁, σ₂, σ₃, τ] using
    rPred.seq (rTag.seq (rLevel.seq rOffset))

end StrongSpernerBitonicStackPopRAM
end FairDivision.FE.Hardness
