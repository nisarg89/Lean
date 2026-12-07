import ArithmeticPrograms.RAM.RamLayoutBaseMonotonicity

/-!
# Shared layout fit from a numerical word-base bound

This generic layout wrapper is moved unchanged from
`SparseExplicitMinorProducerLayoutPolynomial`, which imports this module.
It does not depend on the selected-minor producer or its width polynomial.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A value base below `2^v` fits the same layout as `2^v`.
This is a monotonicity wrapper around the proved Lax layout theorem. -/
theorem sparseFE_layoutFits_of_base_le_pow
    (L : Lax808846Proofs.Compile.Layout)
    (B v w : ℕ)
    (hOne : 1 < B) (hv : 0 < v)
    (hB : B ≤ 2 ^ v)
    (hw : v + Lax109476Proofs.RamTransfer.layoutAllowance L ≤ w) :
    L.FitsWords B w := by
  exact FairDivision.Optimization.RamLayoutBaseMonotonicity.fits_of_base_le_pow
    L B v w hOne hv hB hw

end FairDivision.FE
