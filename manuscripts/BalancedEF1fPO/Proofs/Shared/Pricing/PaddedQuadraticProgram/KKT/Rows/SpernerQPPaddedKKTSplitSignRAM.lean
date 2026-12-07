import Lax109476Proofs.RamResultNegation
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed sign change for positive and negative split LP columns

The unsplit KKT matrix is a lower-bound row. The Lax matrix uses its
negative for the positive copy of an unrestricted variable and its
positive for the negative copy. A single Boolean register selects the
four-step canonical rational sign flip.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTSplitSignRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def applySplitSign : Com :=
  .ite (.eq (.var "base.positiveSplit") (.lit 1))
    Lax109476Proofs.RamResultNegation.negateResult .skip

theorem applySplitSign_spec (B s : ℕ) (q : ℚ)
    (h1 : 1 < B) (hs : s ≤ 1) :
    Spec B
      (fun σ => σ.vars "base.positiveSplit" = s ∧ FractionOutput q σ)
      applySplitSign
      (fun _ τ =>
        FractionOutput (if s = 1 then -q else q) τ ∧
        τ.vars "base.positiveSplit" = s)
      10 := by
  intro σ ⟨hσs, hq⟩
  have hsB : s < B := hs.trans_lt h1
  have hvar : (Expr.var "base.positiveSplit").evalB B σ = some s :=
    by simpa only [hσs] using
      (evalB_var (B := B) (σ := σ) (x := "base.positiveSplit") (hσs ▸ hsB))
  have hone : (Expr.lit 1).evalB B σ = some 1 :=
    evalB_lit h1
  by_cases hsel : s = 1
  · obtain ⟨τ, hr, hneg⟩ :=
      (Lax109476Proofs.RamResultNegation.negateResult_spec
        B q h1) σ hq
    have hcond :
        (Cond.eq (.var "base.positiveSplit") (.lit 1)).evalB B σ =
          some true := by
      exact evalB_condEq_iff.mpr
        ⟨s, 1, hvar, hone, by simp [hsel]⟩
    have hrun := Run.ite_true (d := .skip) hcond hr
    refine ⟨τ, ?_, ?_,
      (hrun.frame_var "base.positiveSplit" (by decide)).trans hσs⟩
    · simpa only [applySplitSign] using hrun.mono (by decide)
    · simpa [hsel] using hneg
  · have hzero : s = 0 := by omega
    have hcond :
        (Cond.eq (.var "base.positiveSplit") (.lit 1)).evalB B σ =
          some false := by
      exact evalB_condEq_iff.mpr
        ⟨s, 1, hvar, hone, by simp [hsel]⟩
    have hrun := Run.ite_false
      (c := Lax109476Proofs.RamResultNegation.negateResult)
      hcond (Run.skip (B := B) (σ := σ))
    refine ⟨σ, ?_, ?_, hσs⟩
    · simpa only [applySplitSign] using hrun.mono (by decide)
    · simpa [hsel] using hq

end FairDivision.FE.SpernerQPPaddedKKTSplitSignRAM
