import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerBoolBlockInputRoleRAM
import Mathlib.Tactic

/-!
# Guarded previous-result wire roles of a Boolean macro

Unary, binary, and constant source gates use different numbers of
previous Boolean results. The fixed threshold test reads an indexed
earlier-result wire only when that operand is present. It otherwise
copies the zero-wire address.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoolBlockPreviousRoleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def preparePreviousRole
    (target argument : String) (threshold : ℕ) : Com :=
  .ite (.lt (.lit threshold) (.var "source.kind"))
    (.assign target
      (.get "block.previousWire" (.var argument)))
    (.assign target (.var "block.zero"))

theorem preparePreviousRole_spec
    {gates wires B : ℕ}
    (previous : Fin gates → Fin wires)
    (target argument : String)
    (threshold kind address : ℕ)
    (zero : Fin wires)
    (hB : threshold < B)
    (hkindB : kind < B)
    (hgatesB : gates < B)
    (hwiresB : wires < B)
    (haddr : threshold < kind → address < gates)
    (htarget : target ≠ "source.kind")
    (htargetZero : target ≠ "block.zero") :
    Spec B
      (fun σ =>
        σ.vars "source.kind" = kind ∧
        σ.vars argument = address ∧
        σ.vars "block.zero" = zero.val ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun i : Fin gates =>
            (previous i).val))
      (preparePreviousRole target argument threshold)
      (fun σ τ =>
        τ.vars target =
          (if h : threshold < kind then
            (previous ⟨address, haddr h⟩).val
          else zero.val) ∧
        τ.vars "source.kind" = kind ∧
        τ.vars "block.zero" = zero.val ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      7 := by
  intro σ ⟨hkind, hargument, hzero, harr⟩
  have ek : (Expr.var "source.kind").evalB B σ =
      some kind := by
    simpa [hkind] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.kind")
        (by simpa [hkind] using hkindB))
  have et : (Expr.lit threshold).evalB B σ =
      some threshold := evalB_lit hB
  have econd := evalB_condLt et ek
  by_cases huse : threshold < kind
  · have htest :
        (Cond.lt (.lit threshold)
          (.var "source.kind")).evalB B σ =
          some true := by
      simpa [huse] using econd
    have haddress : address < gates := haddr huse
    have haddressB : address < B :=
      haddress.trans hgatesB
    have eindex : (Expr.var argument).evalB B σ =
        some address := by
      simpa [hargument] using
        (evalB_var (B := B) (σ := σ)
          (x := argument)
          (by simpa [hargument] using haddressB))
    let v := (previous ⟨address, haddress⟩).val
    have hcell :
        (σ.arrs "block.previousWire")[address]? =
          some v := by
      rw [harr,
        List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using haddress)]
      simp [v]
    have hvB : v < B :=
      (previous ⟨address, haddress⟩).isLt.trans
        hwiresB
    have evalue :
        (Expr.get "block.previousWire"
          (.var argument)).evalB B σ = some v :=
      evalB_get eindex hcell hvB
    let τ := σ.setVar target v
    have r : Run B
        (.assign target
          (.get "block.previousWire"
            (.var argument))) σ τ 3 := by
      simpa [τ, Expr.size] using Run.assign evalue
    have hsize :
        (Cond.lt (.lit threshold)
          (.var "source.kind")).size = 3 := rfl
    have hr : Run B
        (preparePreviousRole target argument threshold)
          σ τ 7 := by
      simpa [preparePreviousRole, hsize] using
        Run.ite_true htest r
    refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [τ, huse, v]
    · simp [τ, htarget.symm, hkind]
    · simp [τ, htargetZero.symm, hzero]
    · simp [τ]
    · simp [τ]
    · simp [τ]
  · have htest :
        (Cond.lt (.lit threshold)
          (.var "source.kind")).evalB B σ =
          some false := by
      simpa [huse] using econd
    have hzB : zero.val < B := zero.isLt.trans hwiresB
    have ez : (Expr.var "block.zero").evalB B σ =
        some zero.val := by
      simpa [hzero] using
        (evalB_var (B := B) (σ := σ)
          (x := "block.zero")
          (by simpa [hzero] using hzB))
    let τ := σ.setVar target zero.val
    have r : Run B
        (.assign target (.var "block.zero"))
        σ τ 2 := by
      simpa [τ, Expr.size] using Run.assign ez
    have hsize :
        (Cond.lt (.lit threshold)
          (.var "source.kind")).size = 3 := rfl
    have hr : Run B
        (preparePreviousRole target argument threshold)
          σ τ 7 :=
      (Run.ite_false htest r).mono
        (by rw [hsize]; omega)
    refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [τ, huse]
    · simp [τ, htarget.symm, hkind]
    · simp [τ, htargetZero.symm, hzero]
    · simp [τ]
    · simp [τ]
    · simp [τ]

end StrongSpernerBoolBlockPreviousRoleRAM
end FairDivision.FE.Hardness
