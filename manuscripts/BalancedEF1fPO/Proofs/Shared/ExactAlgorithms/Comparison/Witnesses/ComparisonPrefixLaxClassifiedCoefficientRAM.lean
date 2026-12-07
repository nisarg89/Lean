import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxNumericCoefficient
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoClassifiedCoefficientRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Constant-cost execution of one classified comparison LP datum

The same canonical rational source bank used by the Pareto writer is
reused as a scratch array name.  Only its contents differ: valuation
cells followed by the comparison box radius.  Numeric kinds 0,1,2
are literals, and kind 3 is a signed source-bank read.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- A uniform branch tree, with one random-access bank lookup only
for a nonliteral entry. -/
def comparisonLaxClassifiedCoefficient : Com :=
  .ite (.lt (.var "fe.entry.kind") (.lit 3))
    (.seq (.assign "fe.literal.kind" (.var "fe.entry.kind"))
      rationalParetoLiteralCoefficient)
    rationalParetoBankCoefficient

/-- Costed selector for the exact numeric descriptor.  The caller
must provide the descriptor registers and represented source bank;
its separate classifier proof supplies those registers. -/
theorem comparisonLaxClassifiedCoefficient_spec
    (B M n m : ℕ) (bank : List ℚ)
    (code : ComparisonLaxNumericCode)
    (hB : 6 < B) (hMB : M < B)
    (hnB : n < B) (hmB : m + 1 < B)
    (hkind : code.kind ≤ 3)
    (hnegative : code.kind = 3 → code.negative ≤ 1)
    (hindex : code.kind = 3 → code.bankIndex < bank.length)
    (hindexB : code.kind = 3 → code.bankIndex < B)
    (hheight : ∀ q ∈ bank, Height q M) :
    Spec B
      (fun σ => Represents "fe.pareto.bank" bank σ ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 3 →
          σ.vars "fe.bank.index" = code.bankIndex ∧
          σ.vars "fe.bank.negative" = code.negative))
      comparisonLaxClassifiedCoefficient
      (fun _ τ => FractionOutput
        (comparisonLaxNumericValue bank code) τ)
      100 := by
  rintro σ ⟨hRep, hn, hm, hk, hBank⟩
  have hkindB : code.kind < B := by omega
  have h3B : 3 < B := by omega
  have hkindEval : (Expr.var "fe.entry.kind").evalB B σ =
      some code.kind := by
    simpa only [hk] using (evalB_var (B := B) (σ := σ)
      (x := "fe.entry.kind") (by simpa only [hk] using hkindB))
  by_cases hLiteral : code.kind < 3
  · have hcond : (Cond.lt (.var "fe.entry.kind") (.lit 3)).evalB B σ =
        some true := by
      simpa only [hLiteral, decide_true] using
        evalB_condLt hkindEval (evalB_lit h3B)
    let υ := σ.setVar "fe.literal.kind" code.kind
    have hAssign : Run B (.assign "fe.literal.kind" (.var "fe.entry.kind"))
        σ υ 2 := Run.assign hkindEval
    obtain ⟨τ, hLit, hOut⟩ :=
      (rationalParetoLiteralCoefficient_spec B n m code.kind
        (by omega) hnB hmB (by omega)) υ
        ⟨by simpa [υ] using hn, by simpa [υ] using hm, by simp [υ]⟩
    have hValue : rationalParetoLiteralValue n m code.kind =
        comparisonLaxNumericValue bank code := by
      unfold rationalParetoLiteralValue comparisonLaxNumericValue
      interval_cases code.kind <;> simp
    have hRun : Run B comparisonLaxClassifiedCoefficient σ τ 86 := by
      unfold comparisonLaxClassifiedCoefficient
      exact Run.ite_true hcond (hAssign.seq hLit)
    refine ⟨τ, hRun.mono (by decide), ?_⟩
    rw [← hValue]
    exact hOut
  · have hk3 : code.kind = 3 := by omega
    have hcond : (Cond.lt (.var "fe.entry.kind") (.lit 3)).evalB B σ =
        some false := by
      simpa only [hLiteral, decide_false] using
        evalB_condLt hkindEval (evalB_lit h3B)
    have hi := hindex hk3
    have hq : Height bank[code.bankIndex] M :=
      hheight _ (List.getElem_mem hi)
    let negative : Bool := decide (code.negative = 1)
    have hFlag : σ.vars "fe.bank.negative" =
        if negative then 1 else 0 := by
      rw [(hBank hk3).2]
      have hbound := hnegative hk3
      by_cases hOne : code.negative = 1
      · simp [negative, hOne]
      · have hzero : code.negative = 0 := by omega
        simp [negative, hzero]
    have hBankSpec : Spec B
        (fun ρ => Represents "fe.pareto.bank" bank ρ ∧
          ρ.vars "fe.bank.index" = code.bankIndex ∧
          ρ.vars "fe.bank.negative" = if negative then 1 else 0)
        rationalParetoBankCoefficient
        (fun _ τ => FractionOutput
          (if negative then -(bank[code.bankIndex]'hi)
            else bank[code.bankIndex]'hi) τ) 42 :=
      rationalParetoBankCoefficient_spec B M bank code.bankIndex negative hi
        (by omega) hMB (hindexB hk3) hq
    obtain ⟨τ, hRead, hOut⟩ := hBankSpec σ
      ⟨hRep, (hBank hk3).1, hFlag⟩
    have hRun : Run B comparisonLaxClassifiedCoefficient σ τ 46 := by
      unfold comparisonLaxClassifiedCoefficient
      exact Run.ite_false hcond hRead
    have hget : bank.getD code.bankIndex 0 = bank[code.bankIndex] :=
      List.getD_eq_getElem bank 0 hi
    have hValue : comparisonLaxNumericValue bank code =
        (if negative then -bank[code.bankIndex] else bank[code.bankIndex]) := by
      unfold comparisonLaxNumericValue
      simp only [hget]
      by_cases hOne : code.negative = 1 <;> simp [hk3, negative, hOne]
    refine ⟨τ, hRun.mono (by decide), ?_⟩
    rw [hValue]
    exact hOut

/-- The bank itself is height-bounded by the source entry/radius cap. -/
theorem comparisonLaxSourceBank_height
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    ∀ q ∈ comparisonLaxSourceBank w R,
      Height q (comparisonLaxSourceHeight w R) := by
  intro q hq
  simp only [comparisonLaxSourceBank,
    List.mem_append, List.mem_singleton] at hq
  rcases hq with hVal | hRadius
  · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hVal
    let pair := finProdFinEquiv.symm index
    have h := comparisonLax_source_height w R pair.1 pair.2
    simpa [fixedAgentFlatRationalValues, pair] using h
  · subst q
    exact comparisonLax_radius_height w R

end FairDivision.FE
