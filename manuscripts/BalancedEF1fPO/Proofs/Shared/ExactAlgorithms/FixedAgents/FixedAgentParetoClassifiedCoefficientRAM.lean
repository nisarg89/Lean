import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoFlatClassifierRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoBankCoefficientRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLiteralCoefficientRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Execute a classified Pareto LP coefficient

After the numeric classifier has set the kind and optional bank
offset, this fixed command writes the exact rational to the `rat.*`
registers. Only a source-bank read has data-dependent cost, and it is
constant in the number of LP rows.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

def rationalParetoNumericCodeValue
    (n m : ℕ) (bank : List ℚ)
    (code : RationalParetoNumericCode) : ℚ :=
  if code.kind = 6 then
    if code.negative = 1 then
      -bank.getD code.bankIndex 0
    else bank.getD code.bankIndex 0
  else rationalParetoLiteralValue n m code.kind

def rationalParetoClassifiedCoefficient : Com :=
  .ite (.lt (.var "fe.entry.kind") (.lit 6))
    (.seq (.assign "fe.literal.kind" (.var "fe.entry.kind"))
      rationalParetoLiteralCoefficient)
    rationalParetoBankCoefficient

/-- Execute either a literal or a signed-bank coefficient. -/
theorem rationalParetoClassifiedCoefficient_spec
    (B M n m : ℕ) (bank : List ℚ)
    (code : RationalParetoNumericCode)
    (hB : 6 < B) (hMB : M < B)
    (hnB : n < B) (hmB : m + 1 < B)
    (hkind : code.kind ≤ 6)
    (hneg : code.kind = 6 → code.negative = 1)
    (hindex : code.kind = 6 → code.bankIndex < bank.length)
    (hindexB : code.kind = 6 → code.bankIndex < B)
    (hheight : ∀ q ∈ bank, Height q M) :
    Spec B
      (fun σ => Represents "fe.pareto.bank" bank σ ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars "fe.entry.kind" = code.kind ∧
        (code.kind = 6 →
          σ.vars "fe.bank.index" = code.bankIndex ∧
          σ.vars "fe.bank.negative" = code.negative))
      rationalParetoClassifiedCoefficient
      (fun _ τ => FractionOutput
        (rationalParetoNumericCodeValue n m bank code) τ)
      100 := by
  rintro σ ⟨hRep, hn, hm, hk, hBank⟩
  have hkindB : code.kind < B := hkind.trans_lt hB
  have hkindEval : (Expr.var "fe.entry.kind").evalB B σ =
      some code.kind := by
    simpa only [hk] using (evalB_var (B := B) (σ := σ)
      (x := "fe.entry.kind") (by simpa only [hk] using hkindB))
  by_cases hLiteral : code.kind < 6
  · have hcond : (Cond.lt (.var "fe.entry.kind") (.lit 6)).evalB B σ =
        some true := by
      simpa only [hLiteral, decide_true] using
        evalB_condLt hkindEval (evalB_lit hB)
    let υ := σ.setVar "fe.literal.kind" code.kind
    have hAssign : Run B (.assign "fe.literal.kind" (.var "fe.entry.kind"))
        σ υ 2 := Run.assign hkindEval
    obtain ⟨τ, hLit, hValue⟩ :=
      (rationalParetoLiteralCoefficient_spec B n m code.kind
        (by omega) hnB hmB (by omega)) υ
        ⟨by simpa [υ] using hn, by simpa [υ] using hm, by simp [υ]⟩
    have hRun : Run B rationalParetoClassifiedCoefficient σ τ 86 := by
      unfold rationalParetoClassifiedCoefficient
      exact Run.ite_true hcond (hAssign.seq hLit)
    refine ⟨τ, hRun.mono (by decide), ?_⟩
    have hk6 : code.kind ≠ 6 := by omega
    simpa only [rationalParetoNumericCodeValue, if_neg hk6] using hValue
  · have hk6 : code.kind = 6 := by omega
    have hcond : (Cond.lt (.var "fe.entry.kind") (.lit 6)).evalB B σ =
        some false := by
      simpa only [hLiteral, decide_false] using
        evalB_condLt hkindEval (evalB_lit hB)
    have hi := hindex hk6
    have hq : Height bank[code.bankIndex] M :=
      hheight _ (List.getElem_mem hi)
    have hBankSpec : Spec B
        (fun ρ => Represents "fe.pareto.bank" bank ρ ∧
          ρ.vars "fe.bank.index" = code.bankIndex ∧
          ρ.vars "fe.bank.negative" = 1)
        rationalParetoBankCoefficient
        (fun _ τ => FractionOutput (-(bank[code.bankIndex]'hi)) τ) 42 :=
      rationalParetoBankCoefficient_spec B M bank code.bankIndex true hi
        (by omega) hMB (hindexB hk6) hq
    obtain ⟨τ, hRead, hValue⟩ := hBankSpec σ
      ⟨hRep, (hBank hk6).1, by simpa only [hneg hk6, ite_true] using (hBank hk6).2⟩
    have hRun : Run B rationalParetoClassifiedCoefficient σ τ 46 := by
      unfold rationalParetoClassifiedCoefficient
      exact Run.ite_false hcond hRead
    have hget : bank.getD code.bankIndex 0 = bank[code.bankIndex] :=
      List.getD_eq_getElem bank 0 hi
    have hvalue : rationalParetoNumericCodeValue n m bank code =
        -bank[code.bankIndex] := by
      unfold rationalParetoNumericCodeValue
      rw [if_pos hk6, hneg hk6, if_pos rfl, hget]
    refine ⟨τ, hRun.mono (by decide), ?_⟩
    rw [hvalue]
    exact hValue

end FairDivision.FE
