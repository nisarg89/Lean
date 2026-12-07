import ArithmeticPrograms.RAM.SparseSelectedMinorWordInput

/-!
# One costed payload-array block reader

The complete FE input header stores each field length in a named
scalar. This command copies that length into the existing generic
array reader's `minor.n` register, then consumes exactly that field's
words from the physical tape. Its arrays are preallocated at the
header length by `sparseFEFixedAgentExtent`.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One header-length-guided physical array read. -/
def sparseFEReadPayloadArray
    (lengthVar arrayName : String) : Com :=
  .seq (.assign "minor.n" (.var lengthVar))
    (sparseReadWordArray arrayName)

/-- The complete block is copied exactly, leaving the next field's
words as input. Every other physical array is untouched. -/
theorem sparseFEReadPayloadArray_spec
    (B : ℕ) (lengthVar arrayName : String)
    (xs rest : List ℕ)
    (hLengthB : xs.length < B)
    (hWordsB : ∀ x ∈ xs, x < B) :
    Spec B
      (fun σ =>
        σ.arrs arrayName = List.replicate xs.length 0 ∧
        σ.vars lengthVar = xs.length ∧
        σ.inp = xs ++ rest)
      (sparseFEReadPayloadArray lengthVar arrayName)
      (fun σ τ =>
        τ.arrs arrayName = xs ∧
        τ.inp = rest ∧
        ∀ b ≠ arrayName,
          τ.arrs b = σ.arrs b)
      (12 * xs.length + 10) := by
  intro σ ⟨hZero, hLength, hInput⟩
  have hEval :
      (Expr.var lengthVar).evalB B σ =
        some xs.length := by
    simpa only [hLength] using
      (evalB_var (B := B) (σ := σ)
        (x := lengthVar) (hLength ▸ hLengthB))
  let υ := σ.setVar "minor.n" xs.length
  have hSet : Run B
      (.assign "minor.n" (.var lengthVar))
      σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hEval
  obtain ⟨τ, hRead, hArray, hTail,
    hMinor, hOther⟩ :=
    (sparseReadWordArray_spec B arrayName xs rest
      hLengthB hWordsB) υ
      ⟨by simpa [υ] using hZero,
        by simp [υ],
        by simpa [υ] using hInput⟩
  have hRun : Run B
      (sparseFEReadPayloadArray lengthVar arrayName)
      σ τ (12 * xs.length + 10) := by
    have hr := hSet.seq hRead
    simpa [sparseFEReadPayloadArray] using
      hr.mono (by omega)
  refine ⟨τ, hRun, hArray, hTail, ?_⟩
  intro b hb
  exact (hOther b hb).trans
    (by simp [υ])

end FairDivision.FE
