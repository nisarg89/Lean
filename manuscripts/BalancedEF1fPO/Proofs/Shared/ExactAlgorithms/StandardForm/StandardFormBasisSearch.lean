import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisCramer
import Mathlib.Data.Finset.Fold

/-!
# Finite exact search over full rational column bases

A selected basis passes if its Cramer candidate is nonnegative and satisfies
all equality rows exactly. The Boolean search over all row-size subsets is
an executable exact decision procedure; its completeness needs the preceding
basic-feasible-point and basis-extension theorems. This direct version calls
generic determinants of row size and therefore does not meet the manuscript's
polynomial bit-time bound. A later optimized solver must exploit the identity
slack columns or use a verified polynomial elimination routine.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact Boolean test of one selected full basis. -/
def standardBasisAccepted {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) : Bool :=
  if hcard : S.card = r then
    let z := standardBasisCramerCandidate A b S hcard
    decide (∀ j, 0 ≤ z j) &&
      decide ((standardRestrictedMatrix A S).mulVec z = b)
  else false

/-- Enumerate all row-size column subsets and accept exactly when one of its
Cramer candidates passes the exact rational test. -/
def standardBasisFeasibilitySearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) : Bool :=
  ((Finset.univ : Finset (Fin c)).powersetCard r).fold
    Bool.or false (standardBasisAccepted A b)

end FairDivision.FE
