import ArithmeticPrograms.RAM.SparseSelectedMinorWordInput
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.OrdinaryCandidateWordData
import Lax109476Proofs.RamReadMatrix
import Lax109476Proofs.WordDecoding
import Mathlib.Tactic

/-!
# Reused counted RAM readers for one physical FE candidate

The ordinary candidate payload uses the published exact-LP library's
interleaved rational-row spelling, followed by one owner word per item.
The two source Specs below reuse the proved rational-row reader and the
existing counted raw-word array reader. The header/array-allocation
program that composes them is a later, separate machine leaf.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamReadMatrix
open Lax109476Proofs.RamMatrixStorage
open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding

/-- Read the exact original rational valuation table, stopping before
its candidate owner row. The fixed command has the published library's
interleaved-rational input convention, matching `encodeRows`. -/
theorem comparisonCandidateReadValuationRows_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (B M : ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnmB : n * m < B)
    (hInputLength :
      (encodeRows v ++ rationalParetoOwnerWords A).length < B)
    (hWords : ∀ z ∈
      encodeRows v ++ rationalParetoOwnerWords A, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.scaled.s").length = n * m ∧
        (σ.arrs "fe.scaled.n").length = n * m ∧
        (σ.arrs "fe.scaled.d").length = n * m ∧
        σ.inp = encodeRows v ++ rationalParetoOwnerWords A ∧
        σ.vars "input.remaining" =
          (encodeRows v ++ rationalParetoOwnerWords A).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = n * m)
      (Lax109476Proofs.RamReadArray.readArray "fe.scaled")
      (fun _ τ =>
        Represents "fe.scaled" (flatten v) τ ∧
        τ.inp = rationalParetoOwnerWords A ∧
        τ.vars "input.remaining" =
          (rationalParetoOwnerWords A).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "vec.n" = n * m)
      ((36 * M.size + 115) * (n * m) + 24) := by
  exact readRows_valid_spec B M n m "fe.scaled" v
    (rationalParetoOwnerWords A) h2 hMB hM
    hnmB hInputLength hWords

/-- Read the remaining owner row into its preallocated physical array.
The command is independent of valuation size and costs `12m+8`. -/
theorem comparisonCandidateReadOwnerWords_spec
    {n m : ℕ} (A : Allocation n m)
    (B : ℕ) (hmB : m < B) (hnB : n < B) :
    Spec B
      (fun σ =>
        σ.arrs "fe.owner" = List.replicate m 0 ∧
        σ.vars "minor.n" = m ∧
        σ.inp = rationalParetoOwnerWords A)
      (sparseReadWordArray "fe.owner")
      (fun σ τ =>
        τ.arrs "fe.owner" = rationalParetoOwnerWords A ∧
        τ.inp = [] ∧ τ.vars "minor.n" = m ∧
        ∀ b ≠ "fe.owner", τ.arrs b = σ.arrs b)
      (12 * m + 8) := by
  have h := sparseReadWordArray_spec B "fe.owner"
    (rationalParetoOwnerWords A) []
    (by simpa [rationalParetoOwnerWords_length] using hmB)
    (ordinaryOwnerWords_bound A B hnB)
  simpa [rationalParetoOwnerWords_length] using h

end FairDivision.FE
