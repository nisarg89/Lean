import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceSemantics
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormPositiveBasis

/-!
# No one-sided nullspace directions in the utility-space LP

The normalization row forces the allocation-weight part of any
nonnegative nullspace direction to vanish. The utility rows then force
every gain coordinate to vanish. Thus every nonzero nullspace direction
has both signs, making objective-preserving support reduction possible.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The utility-space matrix has no nonzero nonnegative nullspace vector. -/
theorem utilitySpace_nonnegative_kernel_zero {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (d : Fin (c + n) → ℚ)
    (hd : ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).mulVec d = 0)
    (hnonneg : ∀ j, 0 ≤ d j) :
    d = 0 := by
  have hnorm := congrFun hd (Fin.last n)
  rw [utilitySpaceMatrix_normalization_row] at hnorm
  have hweight (j : Fin c) : d (Fin.castAdd n j) = 0 := by
    have hle : d (Fin.castAdd n j) ≤
        ∑ k : Fin c, d (Fin.castAdd n k) :=
      Finset.single_le_sum
        (fun k (_ : k ∈ (Finset.univ : Finset (Fin c))) =>
          hnonneg (Fin.castAdd n k))
        (Finset.mem_univ j)
    have hsum : (∑ k : Fin c, d (Fin.castAdd n k)) = 0 := by
      simpa using hnorm
    exact le_antisymm (by simpa [hsum] using hle)
      (hnonneg (Fin.castAdd n j))
  have hgain (i : Fin n) : d (Fin.natAdd c i) = 0 := by
    have hrow := congrFun hd (Fin.castAdd 1 i)
    rw [utilitySpaceMatrix_gain_row] at hrow
    simp only [hweight, mul_zero, Finset.sum_const_zero, zero_sub] at hrow
    simpa using hrow
  funext j
  induction j using Fin.addCases with
  | left j => simpa using hweight j
  | right i => simpa using hgain i

/-- Every nonzero utility-space equality-nullspace direction has a
positive and a negative coordinate. -/
theorem utilitySpace_kernel_mixed {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ)
    (d : Fin (c + n) → ℚ)
    (hd : ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).mulVec d = 0)
    (hne : d ≠ 0) :
    (∃ j, 0 < d j) ∧ (∃ j, d j < 0) := by
  have hminus : ∃ j, d j < 0 := by
    by_contra h
    push Not at h
    exact hne (utilitySpace_nonnegative_kernel_zero
      u base d hd (fun j => h j))
  have hplus : ∃ j, 0 < d j := by
    by_contra h
    push Not at h
    have hdneg :
        ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).mulVec (-d) = 0 := by
      rw [Matrix.mulVec_neg, hd, neg_zero]
    have hzero := utilitySpace_nonnegative_kernel_zero
      u base (-d) hdneg (fun j => neg_nonneg.mpr (h j))
    exact hne (neg_eq_zero.mp hzero)
  exact ⟨hplus, hminus⟩

end FairDivision.FE
