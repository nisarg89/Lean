import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyIndexCore
import Lax808846Proofs.Spec

/-! # The original value-independent copied-coordinate decoder, unchanged -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedOriginalCoordinatesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Recover source row and good coordinates from original copy blocks. -/
def decodeCoordinates : Com :=
  .seq
    (.assign "copy.srcRow"
      (.div (.var "copy.row") (.var "copy.k")))
    (.assign "copy.srcGood"
      (.div (.var "copy.good") (.var "copy.k")))

theorem decodeCoordinates_spec
    (B row good k : ℕ)
    (hrowB : row < B) (hgoodB : good < B)
    (hkB : k < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.row" = row ∧
        σ.vars "copy.good" = good ∧
        σ.vars "copy.k" = k)
      decodeCoordinates
      (fun σ τ =>
        τ.vars "copy.srcRow" = row / k ∧
        τ.vars "copy.srcGood" = good / k ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      8 := by
  intro σ ⟨hrow, hgood, hk⟩
  have hrowEval : (Expr.var "copy.row").evalB B σ =
      some row := by
    simpa only [hrow] using
      (evalB_var (B := B) (σ := σ) (x := "copy.row")
        (by simpa only [hrow] using hrowB))
  have hkEval : (Expr.var "copy.k").evalB B σ =
      some k := by
    simpa only [hk] using
      (evalB_var (B := B) (σ := σ) (x := "copy.k")
        (by simpa only [hk] using hkB))
  have hrowDivEval :
      (Expr.div (.var "copy.row")
        (.var "copy.k")).evalB B σ =
          some (row / k) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hrowEval hkEval
        (lt_of_le_of_lt (Nat.div_le_self row k) hrowB))
  let υ := σ.setVar "copy.srcRow" (row / k)
  have hrRow : Run B
      (.assign "copy.srcRow"
        (.div (.var "copy.row") (.var "copy.k")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hrowDivEval
  have hgoodEval : (Expr.var "copy.good").evalB B υ =
      some good := by
    simpa [υ, hgood] using
      (evalB_var (B := B) (σ := υ) (x := "copy.good")
        (by simpa [υ, hgood] using hgoodB))
  have hkEvalυ : (Expr.var "copy.k").evalB B υ =
      some k := by
    simpa [υ, hk] using
      (evalB_var (B := B) (σ := υ) (x := "copy.k")
        (by simpa [υ, hk] using hkB))
  have hgoodDivEval :
      (Expr.div (.var "copy.good")
        (.var "copy.k")).evalB B υ =
          some (good / k) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hgoodEval hkEvalυ
        (lt_of_le_of_lt (Nat.div_le_self good k) hgoodB))
  let τ := υ.setVar "copy.srcGood" (good / k)
  have hrGood : Run B
      (.assign "copy.srcGood"
        (.div (.var "copy.good") (.var "copy.k")))
      υ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hgoodDivEval
  refine ⟨τ, ?_, ?_, ?_, rfl, rfl⟩
  · simpa [decodeCoordinates] using hrRow.seq hrGood
  · simp [τ, υ]
  · simp [τ]

/-- On original copied population rows and columns, the two decoded
registers are exactly the source finite indices. -/
theorem decodeCoordinates_original_spec
    {n k : ℕ} (hk : 0 < k)
    (i h : Fin n) (a c : Fin k)
    (B : ℕ)
    (hrowB : k * i.val + a.val < B)
    (hgoodB : k * h.val + c.val < B)
    (hkB : k < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.row" = k * i.val + a.val ∧
        σ.vars "copy.good" = k * h.val + c.val ∧
        σ.vars "copy.k" = k)
      decodeCoordinates
      (fun σ τ =>
        τ.vars "copy.srcRow" = i.val ∧
        τ.vars "copy.srcGood" = h.val ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      8 := by
  intro σ hσ
  obtain ⟨τ, hr, hrow, hgood, harr, hout⟩ :=
    decodeCoordinates_spec B
      (k * i.val + a.val)
      (k * h.val + c.val) k hrowB hgoodB hkB σ hσ
  have hdiv := originalBlock_div_copy hk i h a c
  refine ⟨τ, hr, ?_, ?_, harr, hout⟩
  · simpa [hdiv.1] using hrow
  · simpa [hdiv.2] using hgood

end FairDivision.FE.Hardness.ExpandedOriginalCoordinatesRAM
