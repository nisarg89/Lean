import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockOutAddressRAM
import Mathlib.Tactic

/-!
# Fixed output-wire register bank for a Boolean nine-gate block

Nine arithmetic assignments prepare all local fresh-wire addresses.
The source proof exposes their exact order and a constant RAM cost.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockOutRolesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBoolBlockLeafRAM

def outRole (s : Fin 9) : WireRole :=
  match s.val with
  | 0 => .out0
  | 1 => .out1
  | 2 => .out2
  | 3 => .out3
  | 4 => .out4
  | 5 => .out5
  | 6 => .out6
  | 7 => .out7
  | _ => .out8

def setOutRole (s : Fin 9) : Com :=
  .assign (outRole s).name
    (.add (.var "block.base") (.lit s.val))

theorem setOutRole_run
    (B base : ℕ) (s : Fin 9) (σ : Env)
    (hbase : σ.vars "block.base" = base)
    (hsum : base + s.val < B) :
    Run B (setOutRole s) σ
      (σ.setVar (outRole s).name (base + s.val)) 4 := by
  have hb : base < B := by omega
  have hs : s.val < B := by omega
  have eb : (Expr.var "block.base").evalB B σ =
      some base := by
    simpa [hbase] using
      (evalB_var (B := B) (σ := σ)
        (x := "block.base")
        (by simpa [hbase] using hb))
  have es : (Expr.lit s.val).evalB B σ =
      some s.val := evalB_lit hs
  have eadd :
      (Expr.add (.var "block.base") (.lit s.val)).evalB B σ = some (base + s.val) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eb es
        (by simpa only [hbase, Bop.apply_add]
          using hsum))
  simpa [setOutRole, Expr.size] using
    (Run.assign eadd)

/-- One closed command for the nine output-role registers. -/
def prepareAllOutRoles : Com :=
  .seq (setOutRole 0)
    (.seq (setOutRole 1)
      (.seq (setOutRole 2)
        (.seq (setOutRole 3)
          (.seq (setOutRole 4)
            (.seq (setOutRole 5)
              (.seq (setOutRole 6)
                (.seq (setOutRole 7)
                  (setOutRole 8))))))))

theorem prepareAllOutRoles_spec
    (B base : ℕ) (hbound : base + 8 < B) :
    Spec B
      (fun σ => σ.vars "block.base" = base)
      prepareAllOutRoles
      (fun σ τ =>
        (∀ s : Fin 9,
          τ.vars (outRole s).name = base + s.val) ∧
        τ.vars "block.base" = base ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      36 := by
  intro σ hbase
  let σ0 := σ.setVar (outRole 0).name (base + 0)
  let σ1 := σ0.setVar (outRole 1).name (base + 1)
  let σ2 := σ1.setVar (outRole 2).name (base + 2)
  let σ3 := σ2.setVar (outRole 3).name (base + 3)
  let σ4 := σ3.setVar (outRole 4).name (base + 4)
  let σ5 := σ4.setVar (outRole 5).name (base + 5)
  let σ6 := σ5.setVar (outRole 6).name (base + 6)
  let σ7 := σ6.setVar (outRole 7).name (base + 7)
  let σ8 := σ7.setVar (outRole 8).name (base + 8)
  have r0 : Run B (setOutRole 0) σ σ0 4 := by
    apply setOutRole_run B base 0 σ
    · exact hbase
    · omega
  have r1 : Run B (setOutRole 1) σ0 σ1 4 := by
    apply setOutRole_run B base 1 σ0
    · simpa [σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r2 : Run B (setOutRole 2) σ1 σ2 4 := by
    apply setOutRole_run B base 2 σ1
    · simpa [σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r3 : Run B (setOutRole 3) σ2 σ3 4 := by
    apply setOutRole_run B base 3 σ2
    · simpa [σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r4 : Run B (setOutRole 4) σ3 σ4 4 := by
    apply setOutRole_run B base 4 σ3
    · simpa [σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r5 : Run B (setOutRole 5) σ4 σ5 4 := by
    apply setOutRole_run B base 5 σ4
    · simpa [σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r6 : Run B (setOutRole 6) σ5 σ6 4 := by
    apply setOutRole_run B base 6 σ5
    · simpa [σ5, σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r7 : Run B (setOutRole 7) σ6 σ7 4 := by
    apply setOutRole_run B base 7 σ6
    · simpa [σ6, σ5, σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  have r8 : Run B (setOutRole 8) σ7 σ8 4 := by
    apply setOutRole_run B base 8 σ7
    · simpa [σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
    · omega
  let τ := σ8
  have hroles : ∀ s : Fin 9,
      τ.vars (outRole s).name = base + s.val := by
    intro s
    fin_cases s <;>
      simp [τ, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar]
  refine ⟨τ, ?_, hroles, ?_, ?_, ?_, ?_⟩
  · simpa [prepareAllOutRoles] using r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8))))))))
  · simpa [τ, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, outRole, WireRole.name, Env.setVar] using hbase
  · rfl
  · rfl
  · rfl

end StrongSpernerBoolBlockOutRolesRAM
end FairDivision.FE.Hardness
