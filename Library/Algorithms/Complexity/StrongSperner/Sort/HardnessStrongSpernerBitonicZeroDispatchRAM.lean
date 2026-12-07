import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerBitonicMergeDispatchRAM
import Mathlib.Tactic

/-!
# Physical base case for a zero-level bitonic task

Sort and merge tasks at level zero emit no comparators and push no
children. The fixed dispatcher therefore takes its two true branches
and executes `skip`, preserving every array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBitonicZeroDispatchRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBitonicStackRAM

theorem processZeroTask_run
    (B tag : ℕ) (σ : Env)
    (hTag : tag = 0 ∨ tag = 1)
    (hTagσ : σ.vars "schedule.tag" = tag)
    (hLevel : σ.vars "schedule.level" = 0)
    (hB : 3 < B) :
    Run B processTask σ σ 9 := by
  have hTagB : tag < B := by
    rcases hTag with rfl | rfl <;>
      omega
  have eTag :
      (Expr.var "schedule.tag").evalB B σ =
        some tag := by
    simpa [hTagσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.tag")
        (by simpa [hTagσ] using
          hTagB))
  have eTwo :
      (Expr.lit 2).evalB B σ =
        some 2 := evalB_lit (by omega)
  have cOuter :
      (Cond.lt (.var "schedule.tag")
        (.lit 2)).evalB B σ =
          some true := by
    have hlt : tag < 2 := by
      rcases hTag with rfl | rfl <;>
        omega
    simpa [hlt] using
      evalB_condLt eTag eTwo
  have eLevel :
      (Expr.var "schedule.level").evalB B σ =
        some 0 := by
    simpa [hLevel] using
      (evalB_var (B := B) (σ := σ)
        (x := "schedule.level")
        (by simpa [hLevel] using
          (show 0 < B by omega)))
  have eZero :
      (Expr.lit 0).evalB B σ =
        some 0 := evalB_lit (by omega)
  have cZero :
      (Cond.eq (.var "schedule.level")
        (.lit 0)).evalB B σ =
          some true := by
    simpa using evalB_condEq eLevel eZero
  have hview : ∃ inner outer : Com,
      processTask =
        .ite (.lt (.var "schedule.tag") (.lit 2))
          (.ite (.eq (.var "schedule.level") (.lit 0)) .skip inner)
          outer := by
    exact ⟨_, _, rfl⟩
  rcases hview with ⟨inner, outer, hcommand⟩
  rw [hcommand]
  simpa only [Cond.size, Expr.size] using
    (Run.ite_true (d := outer) cOuter
      (Run.ite_true (d := inner) cZero (Run.skip (B := B) (σ := σ))))

end StrongSpernerBitonicZeroDispatchRAM
end FairDivision.FE.Hardness
