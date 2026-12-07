import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisWitness
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Candidate count for the FE boxed rational LP scanner

The standard-form conversion of an `r`-row boxed LP with `c` original
coordinates has `r+c` equality rows and `r+2c` columns. Full bases thus
choose only `c` omitted columns. Although the generic basis scanner can
be exponential when `c` grows, for the FE comparison-margin LP the
original coordinate count is at most `2n`, independent of the number of
items. This gives a polynomial number of candidate bases for fixed `n`.
It is a combinatorial count, not a bit-runtime bound for matrix arithmetic.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The candidate list contains exactly one entry per full-size column
subset. -/
theorem standardBasisCandidateList_length (r c : ℕ) :
    (standardBasisCandidateList r c).length = Nat.choose c r := by
  classical
  have hinj : Function.Injective
      (toColex : Finset (Fin c) → Colex (Finset (Fin c))) := by
    intro S T h
    exact toColex_inj.mp h
  rw [standardBasisCandidateList_eq_selected]
  rw [Finset.length_sort, Finset.card_image_of_injective _ hinj,
    Finset.card_powersetCard]
  simp

/-- In a boxed LP with `r` weak rows and `c` original variables, the
number of full-basis candidates is at most `(r+c+1)^c`. -/
theorem boxedWeakBasis_candidateCount_le (r c : ℕ) :
    (standardBasisCandidateList (r + c) (c + (r + c))).length ≤
      (r + c + 1) ^ c := by
  rw [standardBasisCandidateList_length]
  calc
    Nat.choose (c + (r + c)) (r + c) =
        Nat.choose ((r + c) + c) (r + c) := by rw [Nat.add_comm c (r + c)]
    _ = Nat.choose ((r + c) + c) c := Nat.choose_symm_add
    _ ≤ (r + c + 1) ^ c := Nat.choose_add_le_add_one_pow (r + c) c

end FairDivision.FE
