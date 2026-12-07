import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamRational
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed canonical positive part of one rational FE coordinate

The active-row test uses `max(ξ,0)`, independently of the approximate
point's auxiliary `u` coordinate. A negative canonical fraction becomes
zero; a nonnegative fraction is kept. The command has no array access.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPositiveResultRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def positiveResult : Com :=
  .ite (.eq (.var "rat.s") (.lit 1))
    (Lax109476Proofs.RamPadSelector.constantFraction 0)
    .skip

theorem positiveResult_spec (B : ℕ) (q : ℚ)
    (hB : 1 < B) (hn : q.num.natAbs < B) :
    Spec B (FractionOutput q) positiveResult
      (fun _ τ => FractionOutput (max q 0) τ) 16 := by
  intro σ ⟨hq, hnum, hden, hs⟩
  have hsB : σ.vars "rat.s" < B := hs.trans_lt hB
  have hvar : (Expr.var "rat.s").evalB B σ =
      some (σ.vars "rat.s") := evalB_var hsB
  have hone : (Expr.lit 1).evalB B σ = some 1 :=
    evalB_lit hB
  by_cases hsign : σ.vars "rat.s" = 1
  · have hnonpos : q ≤ 0 := by
      rw [← hq, fractionValue, if_pos hsign, neg_div]
      exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    obtain ⟨τ, hr, hzero⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 hB (by omega)) σ True.intro
    have hc : (Cond.eq (.var "rat.s") (.lit 1)).evalB B σ =
        some true := by
      simpa [hsign] using (evalB_condEq hvar hone)
    exact ⟨τ, by simpa only [positiveResult] using
      (Run.ite_true (d := .skip) hc hr).mono (by decide),
      by simpa [max_eq_right hnonpos] using hzero⟩
  · have hnonneg : 0 ≤ q := by
      rw [← hq, fractionValue, if_neg hsign]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hc : (Cond.eq (.var "rat.s") (.lit 1)).evalB B σ =
        some false := by
      simpa [hsign] using (evalB_condEq hvar hone)
    refine ⟨σ, ?_, ?_⟩
    · simpa only [positiveResult] using
        (Run.ite_false (c := Lax109476Proofs.RamPadSelector.constantFraction 0)
          hc (Run.skip (B := B) (σ := σ))).mono
          (by norm_num [Cond.size, Expr.size])
    · simpa [max_eq_left hnonneg] using
        (show FractionOutput q σ from ⟨hq, hnum, hden, hs⟩)

end FairDivision.FE.SpernerQPPositiveResultRAM
