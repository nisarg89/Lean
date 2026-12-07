import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapOffsetRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed RAM selection of a PURIFY copy's output port

For a positive-length chain, copies before `q` use low leaf ports
`2*copy`; the final copy uses the high port of gate `q-1`. Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputPortRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def selectPurifyCopyPort : Com :=
  .ite (.lt (.var "copy.index") (.var "copy.q"))
    (.assign "copy.port"
      (.add (.var "copy.index") (.var "copy.index")))
    (.assign "copy.port"
      (.var "copy.lastPort"))

theorem selectPurifyCopyPort_spec
    (B q copy : ℕ)
    (hqPos : 0 < q)
    (hqB : q < B)
    (hcopyB : copy < B)
    (hleafB : 2 * copy < B)
    (hlastB : 2 * (q - 1) + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.q" = q ∧
        σ.vars "copy.index" = copy ∧
        σ.vars "copy.lastPort" =
          2 * (q - 1) + 1)
      selectPurifyCopyPort
      (fun σ τ =>
        τ.vars "copy.port" =
          (if copy < q then 2 * copy
          else 2 * (q - 1) + 1) ∧
        τ.vars "copy.index" = copy ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      8 := by
  intro σ ⟨hq, hcopy, hlast⟩
  have ecopy : (Expr.var "copy.index").evalB B σ =
      some copy := by
    simpa [hcopy] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.index")
        (by simpa [hcopy] using hcopyB))
  have eq : (Expr.var "copy.q").evalB B σ =
      some q := by
    simpa [hq] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.q")
        (by simpa [hq] using hqB))
  have econd :
      (Cond.lt (.var "copy.index")
        (.var "copy.q")).evalB B σ =
          some (decide (copy < q)) := by
    simpa [hcopy, hq] using
      evalB_condLt ecopy eq
  by_cases hlow : copy < q
  · have eport :
        (Expr.add (.var "copy.index") (.var "copy.index")).evalB B σ = some (2*copy) := by
      simpa only [Bop.apply_add,two_mul] using
        (evalB_bin (op := .add) ecopy ecopy (by simpa only [Bop.apply_add,← two_mul] using hleafB))
    let τ := σ.setVar "copy.port" (2 * copy)
    have hrAssign : Run B
        (.assign "copy.port"
          (.add (.var "copy.index") (.var "copy.index")))
        σ τ 4 := by
      simpa [τ, Expr.size] using
        Run.assign eport
    have hr : Run B selectPurifyCopyPort
        σ τ 8 := by
      exact (Run.ite_true
        (by simpa [hlow] using econd)
        hrAssign).mono
          (by simp [selectPurifyCopyPort,
            Cond.size, Expr.size] <;> omega)
    exact ⟨τ, hr,
      by simp [τ, hlow],
      by simpa [τ] using hcopy,
      by simp [τ], by simp [τ],
      by simp [τ]⟩
  · have elast :
        (Expr.var "copy.lastPort").evalB B σ =
          some (2 * (q - 1) + 1) := by
      simpa [hlast] using
        (evalB_var (B := B) (σ := σ)
          (x := "copy.lastPort")
          (by simpa [hlast] using hlastB))
    let τ := σ.setVar "copy.port"
      (2 * (q - 1) + 1)
    have hrAssign : Run B
        (.assign "copy.port"
          (.var "copy.lastPort"))
        σ τ 2 := by
      simpa [τ, Expr.size] using
        Run.assign elast
    have hr : Run B selectPurifyCopyPort
        σ τ 8 := by
      exact (Run.ite_false
        (by simpa [hlow] using econd)
        hrAssign).mono
          (by simp [selectPurifyCopyPort,
            Cond.size, Expr.size] <;> omega)
    exact ⟨τ, hr,
      by simp [τ, hlow],
      by simpa [τ] using hcopy,
      by simp [τ], by simp [τ],
      by simp [τ]⟩

end StrongSpernerPurifyInputPortRAM
end FairDivision.FE.Hardness
