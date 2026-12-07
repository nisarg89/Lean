import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorWriterCore
import Lax808846Proofs.Reasoning

/-!
# One counted dynamic-prefix output block

A family field has a fixed-capacity array but a live length in a
register. This wrapper copies that length to the existing natural-word
writer and emits exactly the live prefix, with no padding words on the
expanded payload tape.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The dynamic natural-word block writer costs `11*N+8`. -/
theorem sparseFEWriteLivePrefix_spec
    (B N : ℕ) (source countVar : String)
    (xs : List ℕ)
    (hneq : countVar ≠ "output.count")
    (hNB : N < B)
    (hN : N ≤ xs.length)
    (hwords : ∀ x ∈ xs, x < B) :
    Spec B
      (fun σ =>
        σ.arrs source = xs ∧
        σ.vars countVar = N)
      (sparseFEWriteLivePrefix source countVar)
      (fun σ τ =>
        τ.out = σ.out ++ xs.take N ∧
        τ.arrs = σ.arrs ∧
        τ.vars countVar = N)
      (11 * N + 8) := by
  have hwrite := sparseWriteWordPrefix_spec_with_index
    B N source xs hNB hN hwords
  intro σ ⟨harr, hcount⟩
  have hval :
      (Expr.var countVar).evalB B σ = some N := by
    simpa only [hcount] using
      (evalB_var (B := B) (σ := σ)
        (x := countVar) (hcount ▸ hNB))
  let υ := σ.setVar "output.count" N
  have hrCount : Run B
      (.assign "output.count" (.var countVar))
      σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hval
  obtain ⟨τ, hrWrite, hout, harrτ, hOutputCount, hOutputIndex⟩ :=
    hwrite υ ⟨by simpa [υ] using harr,
      by simp [υ]⟩
  have hCountτ : τ.vars countVar = N := by
    -- The cursor is written, but its actual final value is the same N.
    by_cases hCursor : countVar = "output.i"
    · subst countVar
      exact hOutputIndex
    · rw [hrWrite.frame_var countVar (by
        simp [sparseWriteWordPrefix,
          sparseWriteWordStep, hCursor, Com.wvars])]
      simpa [υ, hneq] using hcount
  refine ⟨τ, ?_, ?_, ?_, hCountτ⟩
  · have hClock : 2 + (11 * N + 6) = 11 * N + 8 := by omega
    simpa only [sparseFEWriteLivePrefix, hClock] using
      hrCount.seq hrWrite
  · simpa [υ] using hout
  · simpa [υ] using harrτ

end FairDivision.FE
