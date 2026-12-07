import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonLaxDimensions
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxInputBits
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonCommonMarginBasisCount
import Mathlib.Tactic

/-!
# Counted exact comparison-face LP serialization

The comparison-face query has a fixed row and column type for every
prefix; unassigned comparison rows contain zeros.  The generic Lax
writer reads its already represented row-major rational array and
emits exactly the words consumed by the verified solver.  Array
construction and the physical index decoder are separate obligations.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The actual array read by the shared counted serializer. -/
def comparisonLaxFlatData {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) : List ℚ :=
  FairDivision.Optimization.flatProgramData
    (comparisonPrefixLaxProgram w anchor R k s)

theorem comparisonLaxFlatData_length
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    (comparisonLaxFlatData w anchor R k s).length =
      comparisonLaxEntryCount n m anchor := by
  simpa [comparisonLaxFlatData, comparisonLaxEntryCount,
    comparisonLaxRows, comparisonLaxColumns] using
    FairDivision.Optimization.flatProgramData_length
      (comparisonPrefixLaxProgram w anchor R k s)

/-- Serialization cost once the concrete flat array is represented.
This theorem deliberately makes the producer precondition visible. -/
theorem comparisonLaxQueryWriter_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (B : ℕ)
    (hB : 1 < B)
    (hHeight : comparisonLaxProgramHeight w R < B)
    (hCount : comparisonLaxEntryCount n m anchor < B) :
    Spec B
      (fun σ =>
        Represents "fe.comparison.lp"
          (comparisonLaxFlatData w anchor R k s) σ ∧
        σ.vars "fe.rows" = comparisonLaxRows n m anchor ∧
        σ.vars "fe.split" = comparisonLaxColumns n anchor ∧
        σ.vars "build.count" = comparisonLaxEntryCount n m anchor)
      (FairDivision.Optimization.writeProgramFromFlatArrayDynamic
        "fe.comparison.lp")
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (comparisonPrefixLaxProgram w anchor R k s))
      (35 * comparisonLaxEntryCount n m anchor + 12) := by
  have hFlat := comparisonPrefixLaxFlatData_height
    w anchor R k s
  have hWrite :=
    FairDivision.Optimization.writeProgramFromFlatArrayDynamic_spec
      (comparisonPrefixLaxProgram w anchor R k s)
      B (comparisonLaxProgramHeight w R) "fe.comparison.lp"
      hB hHeight (by
        simpa [comparisonLaxEntryCount,
          comparisonLaxRows, comparisonLaxColumns] using hCount)
      (by simpa [comparisonLaxFlatData] using hFlat)
  intro σ ⟨hRep, hRows, hColumns, hBuild⟩
  exact hWrite σ ⟨hRep, hRows, hColumns, hBuild⟩

end FairDivision.FE
