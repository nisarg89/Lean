import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceNaturalMatrixCore
import Lax808846Proofs.Spec

/-!
# The same represented source-cell array instruction on arbitrary digits

The original command/read proof has its actual entry-bound premise exposed.
The historical facade derives it from tag<=2; a current finite-grid facade
derives it from digit<=D. Cost7 and all physical registers are unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedSourceTagReadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Read the current source cell's finite category tag. -/
def readSourceTag : Com :=
  .assign "copy.srcTag"
    (.get "source.tags"
      (.add
        (.mul (.var "copy.srcRow") (.var "copy.n"))
        (.var "copy.srcGood")))

theorem readSourceTag_of_bounded_spec
    {n : ℕ} (B : ℕ)
    (sourceTag : Fin n → Fin n → ℕ)
    (i h : Fin n)
    (hnB : n < B) (hcountB : n * n < B)
    (hEntry : sourceTag i h < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" = sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.srcRow" = i.val ∧
        σ.vars "copy.srcGood" = h.val)
      readSourceTag
      (fun σ τ =>
        τ.vars "copy.srcTag" = sourceTag i h ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      7 := by
  intro σ ⟨harr, hn, hrow, hgood⟩
  have hoff := sourceTagCellOffset_val i h
  have hidxNat : i.val * n + h.val < n * n := by
    have hi := (sourceTagCellOffset i h).isLt
    rw [hoff] at hi
    simpa [Nat.mul_comm] using hi
  have hidxB : i.val * n + h.val < B :=
    hidxNat.trans hcountB
  have hmulB : i.val * n < B := by omega
  have hiB : i.val < B := i.isLt.trans hnB
  have hhB : h.val < B := h.isLt.trans hnB
  have htagB : sourceTag i h < B := hEntry
  have hiEval : (Expr.var "copy.srcRow").evalB B σ =
      some i.val := by
    simpa only [hrow] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.srcRow")
        (by simpa only [hrow] using hiB))
  have hnEval : (Expr.var "copy.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ) (x := "copy.n")
        (by simpa only [hn] using hnB))
  have hhEval : (Expr.var "copy.srcGood").evalB B σ =
      some h.val := by
    simpa only [hgood] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.srcGood")
        (by simpa only [hgood] using hhB))
  have hmulEval :
      (Expr.mul (.var "copy.srcRow")
        (.var "copy.n")).evalB B σ =
          some (i.val * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hiEval hnEval
        (by simpa only [Bop.apply_mul] using hmulB))
  have hidxEval :
      (Expr.add
        (.mul (.var "copy.srcRow") (.var "copy.n"))
        (.var "copy.srcGood")).evalB B σ =
          some (i.val * n + h.val) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hmulEval hhEval
        (by simpa only [Bop.apply_add] using hidxB))
  have hcell : (σ.arrs "source.tags")[i.val * n + h.val]? = some (sourceTag i h) := by
    rw [harr]
    have hlist : i.val * n + h.val <
        (sourceTagArrayWords sourceTag).length := by
      simpa [sourceTagArrayWords_length] using hidxNat
    rw [List.getElem?_eq_getElem hlist]
    have hentry := sourceTagArrayWords_get sourceTag i h
    simpa [hoff, Nat.mul_comm] using congrArg some hentry
  have hgetEval :
      (Expr.get "source.tags"
        (.add
          (.mul (.var "copy.srcRow") (.var "copy.n"))
          (.var "copy.srcGood"))).evalB B σ =
            some (sourceTag i h) :=
    evalB_get hidxEval hcell htagB
  let τ := σ.setVar "copy.srcTag" (sourceTag i h)
  refine ⟨τ, ?_, ?_, rfl, rfl⟩
  · simpa [τ, readSourceTag, Expr.size] using
      Run.assign hgetEval
  · simp [τ]

end FairDivision.FE.Hardness.ExpandedSourceTagReadRAM
