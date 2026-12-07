import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxFlatEntries
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamResultNegation
import Lax109476Proofs.RationalArithmeticBounds
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# One signed coefficient from the FE Pareto source bank

The bank contains the original valuation vector, the candidate
utility vector, and its total. After the row/column decoder supplies a
bank index and one sign bit, this fixed command returns the exact
reduced rational in `rat.*`. The separate row/column decoder and bank
producer remain visible obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

def rationalParetoSourceBank {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) : List ℚ :=
  List.ofFn (fixedAgentFlatRationalValues v) ++
    List.ofFn (rationalCandidateValue v A) ++
    [∑ i : Fin n, rationalCandidateValue v A i]

theorem rationalParetoSourceBank_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    (rationalParetoSourceBank v A).length = n * m + n + 1 := by
  simp [rationalParetoSourceBank, Nat.add_assoc]

/-- A signed bank selection never embeds the dimensions in the command. -/
def rationalParetoBankCoefficient : Com :=
  .seq (.assign "vec.i" (.var "fe.bank.index"))
    (.seq (loadLeft "fe.pareto.bank")
      (.seq Lax109476Proofs.RamCopy.leftToResult
        (.ite (.eq (.var "fe.bank.negative") (.lit 1))
          Lax109476Proofs.RamResultNegation.negateResult
          .skip)))

/-- Exact signed bank read, with a cost independent of bank length.
The outer selector must separately prove that its index is the one
prescribed by the structural `RationalParetoEntry`. -/
theorem rationalParetoBankCoefficient_spec
    (B M : ℕ) (qs : List ℚ) (k : ℕ) (negative : Bool)
    (hk : k < qs.length)
    (hB : 1 < B) (hMB : M < B)
    (hkB : k < B) (hq : Height qs[k] M) :
    Spec B
      (fun σ => Represents "fe.pareto.bank" qs σ ∧
        σ.vars "fe.bank.index" = k ∧
        σ.vars "fe.bank.negative" =
          if negative then 1 else 0)
      rationalParetoBankCoefficient
      (fun _ τ => FractionOutput
        (if negative then -qs[k] else qs[k]) τ)
      42 := by
  rintro σ ⟨hrep, hindex, hnegative⟩
  let σ0 := σ.setVar "vec.i" k
  have hindexEval : (Expr.var "fe.bank.index").evalB B σ = some k := by
    simpa only [hindex] using (evalB_var (B := B) (σ := σ)
      (x := "fe.bank.index") (by simpa only [hindex] using hkB))
  have hrIndex : Run B (.assign "vec.i" (.var "fe.bank.index"))
      σ σ0 2 := by
    exact Run.assign hindexEval
  have hrep0 : Represents "fe.pareto.bank" qs σ0 := by
    simpa only [σ0, Represents, arrs_setVar] using hrep
  obtain ⟨υ, hrLoad, hleft⟩ :=
    (loadLeft_spec B "fe.pareto.bank" qs k hk
      hB hkB (hq.1.trans_lt hMB) (hq.2.trans_lt hMB))
      σ0 ⟨hrep0, by simp [σ0]⟩
  obtain ⟨θ, hrCopy, hvalue⟩ :=
    (Lax109476Proofs.RamCopy.leftToResult_spec
      B qs[k] hB (hq.1.trans_lt hMB) (hq.2.trans_lt hMB)) υ hleft
  have hnegativeθ : θ.vars "fe.bank.negative" =
      if negative then 1 else 0 :=
    (hrCopy.frame_var "fe.bank.negative" (by decide)).trans
      ((hrLoad.frame_var "fe.bank.negative" (by decide)).trans
        ((hrIndex.frame_var "fe.bank.negative" (by decide)).trans hnegative))
  cases negative with
  | false =>
      have hflag : θ.vars "fe.bank.negative" = 0 := by
        simpa using hnegativeθ
      have hflagEval : (Expr.var "fe.bank.negative").evalB B θ = some 0 := by
        simpa only [hflag] using (evalB_var (B := B) (σ := θ)
          (x := "fe.bank.negative") (by rw [hflag]; omega))
      have hcond : (Cond.eq (.var "fe.bank.negative") (.lit 1)).evalB B θ =
          some false := by
        simpa using evalB_condEq hflagEval (evalB_lit hB)
      have hskip : Run B .skip θ θ 1 := Run.skip
      have hbranch := Run.ite_false
        (c := Lax109476Proofs.RamResultNegation.negateResult) hcond hskip
      have hrun := hrIndex.seq (hrLoad.seq (hrCopy.seq hbranch))
      refine ⟨θ, ?_, ?_⟩
      · simpa only [rationalParetoBankCoefficient] using
          hrun.mono (K' := 42) (by decide)
      · simpa using hvalue
  | true =>
      have hflag : θ.vars "fe.bank.negative" = 1 := by
        simpa using hnegativeθ
      have hflagEval : (Expr.var "fe.bank.negative").evalB B θ = some 1 := by
        simpa only [hflag] using (evalB_var (B := B) (σ := θ)
          (x := "fe.bank.negative") (by rw [hflag]; exact hB))
      have hcond : (Cond.eq (.var "fe.bank.negative") (.lit 1)).evalB B θ =
          some true := by
        simpa using evalB_condEq hflagEval (evalB_lit hB)
      obtain ⟨τ, hrNeg, hnegValue⟩ :=
        (Lax109476Proofs.RamResultNegation.negateResult_spec B qs[k] hB)
          θ hvalue
      have hbranch := Run.ite_true (d := Com.skip) hcond hrNeg
      have hrun := hrIndex.seq (hrLoad.seq (hrCopy.seq hbranch))
      refine ⟨τ, ?_, ?_⟩
      · simpa only [rationalParetoBankCoefficient] using
          hrun.mono (K' := 42) (by decide)
      · simpa using hnegValue

end FairDivision.FE
