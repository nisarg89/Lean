import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoBankIndices
import ArithmeticPrograms.Rational.NaturalQuotientFractionRAM
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamRecoverySelector
import Lax109476Proofs.RamResultNegation
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Uniform six-case literal coefficient selector

The only literal LP coefficients are zero, one, minus one, the agent
quota `m/n`, its negative, and `m/n+1`. The command is independent of
the agent/item dimensions. The row/column classifier later sets the
`fe.literal.kind` register.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def rationalParetoLiteralValue (n m kind : ℕ) : ℚ :=
  if kind = 0 then 0
  else if kind = 1 then 1
  else if kind = 2 then -1
  else if kind = 3 then ((m / n : ℕ) : ℚ)
  else if kind = 4 then -((m / n : ℕ) : ℚ)
  else (((m / n : ℕ) : ℚ) + 1)

def rationalParetoQuotientPlusOneFraction : Com :=
  .seq (.assign "rat.s" (.lit 0))
    (.seq (.assign "rat.n"
      (.add (.div (.var "fe.m") (.var "fe.n")) (.lit 1)))
      (.assign "rat.d" (.lit 1)))

theorem rationalParetoQuotientPlusOneFraction_spec
    (B n m : ℕ) (hB : 1 < B)
    (hnB : n < B) (hmB : m + 1 < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      rationalParetoQuotientPlusOneFraction
      (fun _ τ => FractionOutput
        (((m / n : ℕ) : ℚ) + 1) τ)
      12 := by
  have hquotLe : m / n ≤ m := Nat.div_le_self m n
  have hquotB : m / n + 1 < B := by omega
  have hValue : (((m / n : ℕ) : ℚ) + 1) = ((m / n + 1 : ℕ) : ℚ) := by simp
  rw [hValue]
  rintro σ ⟨hn, hm⟩
  let σ0 := σ.setVar "rat.s" 0
  let υ := σ0.setVar "rat.n" (m / n + 1)
  let τ := υ.setVar "rat.d" 1
  have hSign : Run B (.assign "rat.s" (.lit 0)) σ σ0 2 :=
    Run.assign (evalB_lit (by omega : 0 < B))
  have hn0 : σ0.vars "fe.n" = n := by simpa [σ0] using hn
  have hm0 : σ0.vars "fe.m" = m := by simpa [σ0] using hm
  have hnEval : (Expr.var "fe.n").evalB B σ0 = some n := by
    simpa only [hn0] using (evalB_var (B := B) (σ := σ0) (x := "fe.n")
      (by simpa only [hn0] using hnB))
  have hmEval : (Expr.var "fe.m").evalB B σ0 = some m := by
    simpa only [hm0] using (evalB_var (B := B) (σ := σ0) (x := "fe.m")
      (by rw [hm0]; omega))
  have hquotEval : (Expr.div (.var "fe.m") (.var "fe.n")).evalB B σ0 =
      some (m / n) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hmEval hnEval
        (by simp only [Bop.apply_div]; omega))
  have hsumEval : (Expr.add (.div (.var "fe.m") (.var "fe.n")) (.lit 1)).evalB B σ0 =
      some (m / n + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hquotEval (evalB_lit hB)
        (by simpa only [Bop.apply_add] using hquotB))
  have hNumerator : Run B
      (.assign "rat.n" (.add (.div (.var "fe.m") (.var "fe.n")) (.lit 1)))
      σ0 υ 6 := by
    simpa only [υ, Expr.size] using Run.assign hsumEval
  have hDenominator : Run B (.assign "rat.d" (.lit 1)) υ τ 2 :=
    Run.assign (evalB_lit hB)
  refine ⟨τ, ?_, ?_⟩
  · simpa only [rationalParetoQuotientPlusOneFraction] using
      (hSign.seq (hNumerator.seq hDenominator)).mono (K' := 12) (by decide)
  · dsimp only [τ, υ, σ0]
    generalize m / n + 1 = value
    simp [FractionOutput, fractionValue]

def rationalParetoLiteralCoefficient : Com :=
  .ite (.eq (.var "fe.literal.kind") (.lit 0))
    (Lax109476Proofs.RamPadSelector.constantFraction 0)
  (.ite (.eq (.var "fe.literal.kind") (.lit 1))
    (Lax109476Proofs.RamPadSelector.constantFraction 1)
  (.ite (.eq (.var "fe.literal.kind") (.lit 2))
    Lax109476Proofs.RamRecoverySelector.negativeOne
  (.ite (.eq (.var "fe.literal.kind") (.lit 3))
    SpernerQPLinearCoefficientRAM.quotientFraction
  (.ite (.eq (.var "fe.literal.kind") (.lit 4))
    (.seq SpernerQPLinearCoefficientRAM.quotientFraction
      Lax109476Proofs.RamResultNegation.negateResult)
    rationalParetoQuotientPlusOneFraction))))

/-- Fixed branch depth; the quotient is an integer operation on the
dimension registers. -/
theorem rationalParetoLiteralCoefficient_spec
    (B n m kind : ℕ)
    (hB : 5 < B) (hnB : n < B) (hmB : m + 1 < B)
    (hkind : kind ≤ 5) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "fe.literal.kind" = kind)
      rationalParetoLiteralCoefficient
      (fun _ τ => FractionOutput
        (rationalParetoLiteralValue n m kind) τ)
      80 := by
  have hzero := Lax109476Proofs.RamPadSelector.constantFraction_spec
    B 0 (by omega : 1 < B) (by omega)
  have hone := Lax109476Proofs.RamPadSelector.constantFraction_spec
    B 1 (by omega : 1 < B) (by omega)
  have hnegOne := Lax109476Proofs.RamRecoverySelector.negativeOne_spec
    B (by omega : 1 < B)
  have hquot := SpernerQPLinearCoefficientRAM.quotientFraction_spec
    B n m (by omega : 1 < B) hnB (by omega)
  have hquotPlus := rationalParetoQuotientPlusOneFraction_spec
    B n m (by omega : 1 < B) hnB hmB
  have hflip := Lax109476Proofs.RamResultNegation.negateResult_spec
    B (((m / n : ℕ) : ℚ)) (by omega : 1 < B)
  rintro σ ⟨hn, hm, hk⟩
  have hkindEval : (Expr.var "fe.literal.kind").evalB B σ = some kind := by
    simpa only [hk] using (evalB_var (B := B) (σ := σ)
      (x := "fe.literal.kind") (by rw [hk]; omega))
  have hCond (tag : ℕ) (htag : tag < B) :
      (Cond.eq (.var "fe.literal.kind") (.lit tag)).evalB B σ =
        some (kind == tag) :=
    evalB_condEq hkindEval (evalB_lit htag)
  interval_cases kind
  · obtain ⟨τ, hr, hValue⟩ := hzero σ True.intro
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 10 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_true (by simpa using hCond 0 (by omega)) hr
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hValue⟩
  · obtain ⟨τ, hr, hValue⟩ := hone σ True.intro
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 14 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_false (by simpa using hCond 0 (by omega))
        (Run.ite_true (by simpa using hCond 1 (by omega)) hr)
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hValue⟩
  · obtain ⟨τ, hr, hValue⟩ := hnegOne σ True.intro
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 18 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_false (by simpa using hCond 0 (by omega))
        (Run.ite_false (by simpa using hCond 1 (by omega))
          (Run.ite_true (by simpa using hCond 2 (by omega)) hr))
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hValue⟩
  · obtain ⟨τ, hr, hValue⟩ := hquot σ ⟨hn, hm⟩
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 26 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_false (by simpa using hCond 0 (by omega))
        (Run.ite_false (by simpa using hCond 1 (by omega))
          (Run.ite_false (by simpa using hCond 2 (by omega))
            (Run.ite_true (by simpa using hCond 3 (by omega)) hr)))
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hValue.1⟩
  · obtain ⟨υ, hqRun, hqValue⟩ := hquot σ ⟨hn, hm⟩
    obtain ⟨τ, hnRun, hnValue⟩ := hflip υ hqValue.1
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 34 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_false (by simpa using hCond 0 (by omega))
        (Run.ite_false (by simpa using hCond 1 (by omega))
          (Run.ite_false (by simpa using hCond 2 (by omega))
            (Run.ite_false (by simpa using hCond 3 (by omega))
              (Run.ite_true (by simpa using hCond 4 (by omega)) (hqRun.seq hnRun)))))
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hnValue⟩
  · obtain ⟨τ, hr, hValue⟩ := hquotPlus σ ⟨hn, hm⟩
    have hRun : Run B rationalParetoLiteralCoefficient σ τ 32 := by
      unfold rationalParetoLiteralCoefficient
      exact Run.ite_false (by simpa using hCond 0 (by omega))
        (Run.ite_false (by simpa using hCond 1 (by omega))
          (Run.ite_false (by simpa using hCond 2 (by omega))
            (Run.ite_false (by simpa using hCond 3 (by omega))
              (Run.ite_false (by simpa using hCond 4 (by omega)) hr))))
    exact ⟨τ, hRun.mono (by decide), by simpa [rationalParetoLiteralValue] using hValue⟩

end FairDivision.FE
