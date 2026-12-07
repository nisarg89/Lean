import Lax109476Proofs.RamRationalArrays

/-!
# Ordinary Section 5 input data

The ordinary rational input structure and its literal input words are moved
unchanged from `SparseExplicitMinorSection5OrdinaryTM2`; the underlying literal
word tape is moved unchanged from `SparseExplicitMinorOrdinaryInput`. Both
facades import this module and retain all their original theorems.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RamRationalArrays

/-- The ordinary logical FE input, without any precomputed minor family. -/
def sparseFEOrdinaryWordTape
    {n m : ℕ} (center : Fin (n * m) → ℚ)
    (radius : ℚ) : List ℕ :=
  let xs := List.ofFn center
  [m, xs.length] ++
    xs.map rationalSign ++
    xs.map (fun q => q.num.natAbs) ++
    xs.map (fun q => q.den) ++
    Lax109476.RationalEncoding.encodeRational radius

/-- Ordinary rational valuation input, with no selected-minor records
or precomputed perturbation. -/
structure SparseFESection5OrdinaryCase (n : ℕ) (anchor : Fin n) where
  m : ℕ
  center : Fin (n * m) → ℚ
  radius : ℚ
  radiusPositive : 0 < radius

def sparseFESection5OrdinaryInputWords
    {n : ℕ} {anchor : Fin n}
    (a : SparseFESection5OrdinaryCase n anchor) : List ℕ :=
  sparseFEOrdinaryWordTape a.center a.radius

end FairDivision.FE
