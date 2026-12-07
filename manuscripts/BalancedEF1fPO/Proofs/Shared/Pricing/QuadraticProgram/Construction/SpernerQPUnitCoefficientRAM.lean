import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientNumeric
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamRecoverySelector
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed zero-or-unit FE coefficient branches

Every literal FE QP row coefficient is selected by equality of two bounded
natural indices. These fixed commands produce canonical rational `0`, `1`,
or `-1` triples and preserve both comparison registers.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPUnitCoefficientRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def positiveDelta : Com :=
  .ite (.eq (.var "base.a") (.var "base.b"))
    (Lax109476Proofs.RamPadSelector.constantFraction 1)
    (Lax109476Proofs.RamPadSelector.constantFraction 0)

def negativeDelta : Com :=
  .ite (.eq (.var "base.a") (.var "base.b"))
    Lax109476Proofs.RamRecoverySelector.negativeOne
    (Lax109476Proofs.RamPadSelector.constantFraction 0)

theorem positiveDelta_spec (B a b : ℕ)
    (hB : 1 < B) (ha : a < B) (hb : b < B) :
    Spec B
      (fun σ => σ.vars "base.a" = a ∧ σ.vars "base.b" = b)
      positiveDelta
      (fun _ τ =>
        FractionOutput (if a = b then (1 : ℚ) else 0) τ ∧
        τ.vars "base.a" = a ∧ τ.vars "base.b" = b)
      16 := by
  have hone := Lax109476Proofs.RamPadSelector.constantFraction_spec
    B 1 hB hB
  have hzero := Lax109476Proofs.RamPadSelector.constantFraction_spec
    B 0 hB (by omega)
  rintro σ ⟨hσa, hσb⟩
  have hea : (Expr.var "base.a").evalB B σ = some a := by
    simpa only [hσa] using (evalB_var (by omega : σ.vars "base.a" < B))
  have heb : (Expr.var "base.b").evalB B σ = some b := by
    simpa only [hσb] using (evalB_var (by omega : σ.vars "base.b" < B))
  by_cases heq : a = b
  · obtain ⟨τ, hr, hout⟩ := hone σ trivial
    have hc : (Cond.eq (.var "base.a") (.var "base.b")).evalB B σ =
        some true := by
      simpa [heq] using evalB_condEq hea heb
    refine ⟨τ, (Run.ite_true hc hr).mono (by decide), ?_, ?_, ?_⟩
    · simpa [heq] using hout
    · exact (hr.frame_var "base.a" (by decide)).trans hσa
    · exact (hr.frame_var "base.b" (by decide)).trans hσb
  · obtain ⟨τ, hr, hout⟩ := hzero σ trivial
    have hc : (Cond.eq (.var "base.a") (.var "base.b")).evalB B σ =
        some false := by
      simpa [heq] using evalB_condEq hea heb
    refine ⟨τ, (Run.ite_false hc hr).mono (by decide), ?_, ?_, ?_⟩
    · simpa [heq] using hout
    · exact (hr.frame_var "base.a" (by decide)).trans hσa
    · exact (hr.frame_var "base.b" (by decide)).trans hσb

theorem negativeDelta_spec (B a b : ℕ)
    (hB : 1 < B) (ha : a < B) (hb : b < B) :
    Spec B
      (fun σ => σ.vars "base.a" = a ∧ σ.vars "base.b" = b)
      negativeDelta
      (fun _ τ =>
        FractionOutput (if a = b then (-1 : ℚ) else 0) τ ∧
        τ.vars "base.a" = a ∧ τ.vars "base.b" = b)
      16 := by
  have hneg := Lax109476Proofs.RamRecoverySelector.negativeOne_spec B hB
  have hzero := Lax109476Proofs.RamPadSelector.constantFraction_spec
    B 0 hB (by omega)
  rintro σ ⟨hσa, hσb⟩
  have hea : (Expr.var "base.a").evalB B σ = some a := by
    simpa only [hσa] using (evalB_var (by omega : σ.vars "base.a" < B))
  have heb : (Expr.var "base.b").evalB B σ = some b := by
    simpa only [hσb] using (evalB_var (by omega : σ.vars "base.b" < B))
  by_cases heq : a = b
  · obtain ⟨τ, hr, hout⟩ := hneg σ trivial
    have hc : (Cond.eq (.var "base.a") (.var "base.b")).evalB B σ =
        some true := by
      simpa [heq] using evalB_condEq hea heb
    refine ⟨τ, (Run.ite_true hc hr).mono (by decide), ?_, ?_, ?_⟩
    · simpa [heq] using hout
    · exact (hr.frame_var "base.a" (by decide)).trans hσa
    · exact (hr.frame_var "base.b" (by decide)).trans hσb
  · obtain ⟨τ, hr, hout⟩ := hzero σ trivial
    have hc : (Cond.eq (.var "base.a") (.var "base.b")).evalB B σ =
        some false := by
      simpa [heq] using evalB_condEq hea heb
    refine ⟨τ, (Run.ite_false hc hr).mono (by decide), ?_, ?_, ?_⟩
    · simpa [heq] using hout
    · exact (hr.frame_var "base.a" (by decide)).trans hσa
    · exact (hr.frame_var "base.b" (by decide)).trans hσb

end FairDivision.FE.SpernerQPUnitCoefficientRAM
