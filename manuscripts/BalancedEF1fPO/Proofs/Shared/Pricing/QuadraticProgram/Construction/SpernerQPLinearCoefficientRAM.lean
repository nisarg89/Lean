import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPRhsNumeric
import ArithmeticPrograms.Rational.NaturalQuotientFractionRAM
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamResultNegation
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed linear-objective coefficient for FE KKT stationarity rows

The ξ coordinates have the manuscript-encoding's natural quotient `m/n`;
price and positive-part coordinates have coefficient one. The command
reads only the dimension registers and emits a canonical integer rational.
The Nat-versus-rational quotient statement audit is recorded separately
in `SpernerRationalQPMatrixAudit`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPLinearCoefficientRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

def selectLinearCoefficient : Com :=
  .ite (.lt (.var "base.col") (.var "fe.n"))
    quotientFraction
    (Lax109476Proofs.RamPadSelector.constantFraction 1)

theorem selectLinearCoefficient_spec (B n m : ℕ)
    (c : Fin (n + (m + n)))
    (hB : 1 < B) (hnB : n < B) (hmB : m < B)
    (hcB : c.val < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧ σ.vars "base.col" = c.val)
      selectLinearCoefficient
      (fun _ τ =>
        FractionOutput (spernerQPLinearNumeric n m c.val) τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m ∧
        τ.vars "base.col" = c.val)
      16 := by
  rintro σ ⟨hn, hm, hc⟩
  have hcol : (Expr.var "base.col").evalB B σ = some c.val := by
    simpa only [hc] using (evalB_var (B := B) (σ := σ)
      (x := "base.col") (by simpa only [hc] using hcB))
  have hdim : (Expr.var "fe.n").evalB B σ = some n := by
    simpa only [hn] using (evalB_var (B := B) (σ := σ)
      (x := "fe.n") (by simpa only [hn] using hnB))
  by_cases hcn : c.val < n
  · obtain ⟨τ, hr, hvalue, hnτ, hmτ⟩ :=
      (quotientFraction_spec B n m hB hnB hmB) σ ⟨hn, hm⟩
    have hcond : (Cond.lt (.var "base.col") (.var "fe.n")).evalB B σ =
        some true := by
      simpa [hcn] using evalB_condLt hcol hdim
    have hrun := Run.ite_true
      (d := Lax109476Proofs.RamPadSelector.constantFraction 1) hcond hr
    refine ⟨τ, ?_, ?_, hnτ, hmτ,
      (hr.frame_var "base.col" (by decide)).trans hc⟩
    · simpa only [selectLinearCoefficient] using
        hrun.mono (K' := 16) (by decide)
    · simpa only [spernerQPLinearNumeric, if_pos hcn] using hvalue
  · obtain ⟨τ, hr, hvalue⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 1 hB hB) σ True.intro
    have hcond : (Cond.lt (.var "base.col") (.var "fe.n")).evalB B σ =
        some false := by
      simpa [hcn] using evalB_condLt hcol hdim
    have hrun := Run.ite_false (c := quotientFraction) hcond hr
    refine ⟨τ, ?_, ?_,
      (hr.frame_var "fe.n" (by decide)).trans hn,
      (hr.frame_var "fe.m" (by decide)).trans hm,
      (hr.frame_var "base.col" (by decide)).trans hc⟩
    · simpa only [selectLinearCoefficient] using
        hrun.mono (K' := 16) (by decide)
    · simpa only [spernerQPLinearNumeric, if_neg hcn, Nat.cast_one] using hvalue

/-- The lower stationarity row uses the opposite upper-bound RHS sign. -/
def selectNegativeLinearCoefficient : Com :=
  .seq selectLinearCoefficient
    Lax109476Proofs.RamResultNegation.negateResult

theorem selectNegativeLinearCoefficient_spec (B n m : ℕ)
    (c : Fin (n + (m + n)))
    (hB : 1 < B) (hnB : n < B) (hmB : m < B)
    (hcB : c.val < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧ σ.vars "base.col" = c.val)
      selectNegativeLinearCoefficient
      (fun _ τ =>
        FractionOutput (-spernerQPLinearNumeric n m c.val) τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m ∧
        τ.vars "base.col" = c.val)
      20 := by
  intro σ hσ
  obtain ⟨τ₁, hr₁, hvalue, hn₁, hm₁, hc₁⟩ :=
    (selectLinearCoefficient_spec B n m c hB hnB hmB hcB)
      σ hσ
  obtain ⟨τ₂, hr₂, hneg⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B (spernerQPLinearNumeric n m c.val) hB)
      τ₁ hvalue
  refine ⟨τ₂, ?_, hneg,
    (hr₂.frame_var "fe.n" (by decide)).trans hn₁,
    (hr₂.frame_var "fe.m" (by decide)).trans hm₁,
    (hr₂.frame_var "base.col" (by decide)).trans hc₁⟩
  simpa only [selectNegativeLinearCoefficient] using hr₁.seq hr₂

end FairDivision.FE.SpernerQPLinearCoefficientRAM
