import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Explicit finite array coordinates for the FE selected-price QP

The selected-price QP uses three named coordinate families. The rational
ellipsoid solver and costed RAM arrays use a single Fin index. This explicit
sum-of-Fin equivalence fixes the order: row potentials, prices, then
positive-part auxiliaries. It is computational rather than a classical
enumeration, so array serialization can use the same order.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

/-- The manuscript's three QP variable families as one contiguous array. -/
def spernerQPVarFinEquiv (n m : ℕ) :
    SpernerQPVar n m ≃ Fin (n + (m + n)) :=
  (spernerQPVarSumEquiv n m).trans
    (((Equiv.refl (Fin n)).sumCongr
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))).trans
      (finSumFinEquiv : Fin n ⊕ Fin (m + n) ≃
        Fin (n + (m + n))))

/-- A QP vector is exactly the array obtained by the fixed coordinate
ordering. -/
theorem spernerQPVar_sum_fin {n m : ℕ} {K : Type*}
    [AddCommMonoid K] (f : SpernerQPVar n m → K) :
    (∑ col : SpernerQPVar n m, f col) =
      ∑ j : Fin (n + (m + n)),
        f ((spernerQPVarFinEquiv n m).symm j) := by
  exact Fintype.sum_equiv (spernerQPVarFinEquiv n m)
    f _ (by intro col; simp)

end FairDivision.FE
