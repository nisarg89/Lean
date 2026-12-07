import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakSlackReducedCramer
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisCount

/-! Basis enumeration count for the reduced weak-slack scanner. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- Full bases of an `r`-row, `c`-variable weak system can be enumerated
among at most `(r+2c+1)^(2c)` subsets. This counts candidates only; the
reduced Cramer module bounds the determinant order separately. -/
theorem weakSlackBasis_candidateCount_le (r c : ℕ) :
    (standardBasisCandidateList r (c + c + r)).length ≤
      (r + (c + c) + 1) ^ (c + c) := by
  rw [standardBasisCandidateList_length]
  calc
    Nat.choose (c + c + r) r =
        Nat.choose (r + (c + c)) r := by
          congr 1
          omega
    _ = Nat.choose (r + (c + c)) (c + c) := Nat.choose_symm_add
    _ ≤ (r + 1) ^ (c + c) :=
      Nat.choose_add_le_add_one_pow r (c + c)
    _ ≤ (r + (c + c) + 1) ^ (c + c) := by
      gcongr
      omega

end FairDivision.FE
