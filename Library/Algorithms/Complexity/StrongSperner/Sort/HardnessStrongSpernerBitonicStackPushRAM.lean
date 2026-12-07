import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicStackRAM
import Mathlib.Tactic

/-!
# Physical bounded execution of one bitonic task-stack push

The three task columns are separate fixed-length arrays. This module
proves the exact effect and RAM cost of their shared push command for
scalar-only operands, including all three range checks.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicStackPushRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM

/-- Stack-push operands may read scalars but cannot read a stack array
that an earlier store in the same push has modified. -/
def ScalarOnly : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .get _ _ => False
  | .bin _ e f => ScalarOnly e ∧ ScalarOnly f

theorem scalarOnly_evalB_setArr
    {B : ℕ} {e : Expr}
    (he : ScalarOnly e)
    (σ : Env) (a : String) (i value : ℕ) :
    e.evalB B (σ.setArr a i value) =
      e.evalB B σ := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | get a j => cases he
  | bin op e f ihe ihf =>
      rcases he with ⟨he, hf⟩
      simp only [Expr.evalB,
        ihe he, ihf hf]

/-- Exact state after three column writes and one stack-pointer
increment. -/
def pushedState
    (σ : Env) (sp tag level offset : ℕ) : Env :=
  (((σ.setArr "schedule.stack.tag" sp tag).setArr
      "schedule.stack.level" sp level).setArr
      "schedule.stack.offset" sp offset).setVar
        "schedule.sp" (sp + 1)

/-- One fixed push consumes a constant number of RAM steps apart
from the syntactic sizes of its three scalar expressions. -/
theorem pushTask_run
    (B sp tagValue levelValue offsetValue : ℕ)
    (tag level offset : Expr)
    (σ : Env)
    (htagScalar : ScalarOnly tag)
    (hlevelScalar : ScalarOnly level)
    (hoffsetScalar : ScalarOnly offset)
    (hsp : σ.vars "schedule.sp" = sp)
    (hspNextB : sp + 1 < B)
    (hTagLength :
      sp < (σ.arrs "schedule.stack.tag").length)
    (hLevelLength :
      sp < (σ.arrs "schedule.stack.level").length)
    (hOffsetLength :
      sp < (σ.arrs "schedule.stack.offset").length)
    (eTag : tag.evalB B σ = some tagValue)
    (eLevel : level.evalB B σ = some levelValue)
    (eOffset : offset.evalB B σ = some offsetValue) :
    Run B (pushTask tag level offset) σ
      (pushedState σ sp tagValue
        levelValue offsetValue)
      (10 + tag.size + level.size +
        offset.size) := by
  have eSp :
      (Expr.var "schedule.sp").evalB B σ =
        some sp := by
    simpa [hsp] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.sp")
        (by simpa [hsp] using
          (lt_trans
            (Nat.lt_succ_self sp) hspNextB)))
  let σ₁ := σ.setArr
    "schedule.stack.tag" sp tagValue
  have rTag : Run B
      (.store "schedule.stack.tag"
        (.var "schedule.sp") tag)
      σ σ₁ (2 + tag.size) := by
    simpa [σ₁, Expr.size,
      Nat.add_assoc] using
        (Run.store eSp eTag hTagLength)
  have eSp₁ :
      (Expr.var "schedule.sp").evalB B σ₁ =
        some sp := by
    simpa [σ₁] using eSp
  have eLevel₁ :
      level.evalB B σ₁ =
        some levelValue := by
    rw [scalarOnly_evalB_setArr hlevelScalar]
    exact eLevel
  let σ₂ := σ₁.setArr
    "schedule.stack.level" sp levelValue
  have rLevel : Run B
      (.store "schedule.stack.level"
        (.var "schedule.sp") level)
      σ₁ σ₂ (2 + level.size) := by
    have hlen :
        sp <
          (σ₁.arrs "schedule.stack.level").length := by
      simpa [σ₁, Env.setArr] using
        hLevelLength
    simpa [σ₂, Expr.size,
      Nat.add_assoc] using
        (Run.store eSp₁ eLevel₁ hlen)
  have eSp₂ :
      (Expr.var "schedule.sp").evalB B σ₂ =
        some sp := by
    simpa [σ₂, σ₁] using eSp
  have eOffset₂ :
      offset.evalB B σ₂ =
        some offsetValue := by
    rw [scalarOnly_evalB_setArr hoffsetScalar]
    rw [scalarOnly_evalB_setArr hoffsetScalar]
    exact eOffset
  let σ₃ := σ₂.setArr
    "schedule.stack.offset" sp offsetValue
  have rOffset : Run B
      (.store "schedule.stack.offset"
        (.var "schedule.sp") offset)
      σ₂ σ₃ (2 + offset.size) := by
    have hlen :
        sp <
          (σ₂.arrs "schedule.stack.offset").length := by
      simpa [σ₂, σ₁, Env.setArr] using
        hOffsetLength
    simpa [σ₃, Expr.size,
      Nat.add_assoc] using
        (Run.store eSp₂ eOffset₂ hlen)
  have eSp₃ :
      (Expr.var "schedule.sp").evalB B σ₃ =
        some sp := by
    simpa [σ₃, σ₂, σ₁] using eSp
  have eOne :
      (Expr.lit 1).evalB B σ₃ =
        some 1 := evalB_lit (by omega)
  have eNext :
      (Expr.add (.var "schedule.sp")
        (.lit 1)).evalB B σ₃ =
          some (sp + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eSp₃ eOne hspNextB)
  have rInc : Run B
      (.assign "schedule.sp"
        (.add (.var "schedule.sp")
          (.lit 1)))
      σ₃ (σ₃.setVar
        "schedule.sp" (sp + 1)) 4 := by
    simpa [Expr.size] using
      (Run.assign eNext)
  have rAll :=
    rTag.seq (rLevel.seq
      (rOffset.seq rInc))
  have hcommand : pushTask tag level offset =
      .seq (.store "schedule.stack.tag" (.var "schedule.sp") tag)
        (.seq (.store "schedule.stack.level" (.var "schedule.sp") level)
          (.seq (.store "schedule.stack.offset" (.var "schedule.sp") offset)
            (.assign "schedule.sp"
              (.add (.var "schedule.sp") (.lit 1))))) := rfl
  rw [hcommand]
  simpa [pushedState, σ₁, σ₂, σ₃] using
    rAll.mono (by omega)

end StrongSpernerBitonicStackPushRAM
end FairDivision.FE.Hardness
