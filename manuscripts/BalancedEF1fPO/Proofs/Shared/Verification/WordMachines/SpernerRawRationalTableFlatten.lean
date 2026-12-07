import ArithmeticPrograms.Rational.RationalTableReconstruction
import Lax109476Proofs.RamMatrixStorage

/-!
# Row-major FE table representation agrees with Lax matrix storage

The public FE bitstream and the imported rational-matrix RAM routines
use the same `Fin (n*m)` order. This theorem lets the raw valuation
reader feed the Section 3 label arithmetic without a permutation.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalTableFlatten

open Lax109476Proofs.RamMatrixStorage

/-- The two row-major lists are definitionally the same finite-product
indexing, modulo their surface constructors. -/
theorem rationalTableEntries_eq_flatten
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    rationalTableEntries v = flatten v := by
  rw [rationalTableEntries_eq_ofFn]
  rfl

end FairDivision.FE.SpernerRawRationalTableFlatten
