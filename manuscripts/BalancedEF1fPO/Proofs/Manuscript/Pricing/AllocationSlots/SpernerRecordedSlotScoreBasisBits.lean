import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotScoreExpansion

/-!
# Polynomial input height of fixed-sign score basis evaluations

The fixed-slot score enters the augmented query matrix only at the zero
vector and at one coordinate unit vector. Its explicit expansion reduces
those evaluations to a selected valuation sum or one rank-price coefficient.
The valuation sums share the table denominator.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A polynomial envelope for zero and basis evaluations of one fixed-sign
slot score. It depends only on the rational instance and dimensions. -/
def spernerRecordedSlotScoreBasisBudget {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ) : ℕ :=
  32 * (1 + Nat.size n + Nat.size m +
    rationalTableInputBits v + sparseRatBits rho + sparseRatBits eps)

/-- The fixed-sign score constant is short. -/
theorem sparseRatBits_recordedSlotScore_zero_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m) :
    sparseRatBits
      (spernerRecordedSlotScore v
        (spernerRationalWeight n rho (fun _ => 0))
        (fun _ => 0) eps sign S) ≤
      spernerRecordedSlotScoreBasisBudget v rho eps := by
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_zero]
  have h := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
    v S.allocation Finset.univ rho
  unfold spernerRecordedSlotScoreBasisBudget
  omega

/-- A unit weight coordinate adds one short agent-fiber valuation sum. -/
theorem sparseRatBits_recordedSlotScore_weightBasis_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (i : Fin n) :
    sparseRatBits
      (spernerRecordedSlotScore v
        (spernerRationalWeight n rho
          (fun j => if j = i then 1 else 0))
        (fun _ => 0) eps sign S) ≤
      spernerRecordedSlotScoreBasisBudget v rho eps := by
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_weightBasis]
  have hbase := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
    v S.allocation Finset.univ rho
  have hslope := sparseRatBits_membershipWeightSlope_le n rho
  have hfiber := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
    v S.allocation (spernerRecordedSlotAgentItems S i)
      (1 - (n : ℚ) * rho)
  have hadd := sparseRatAdd_bits
    (rho * spernerSelectedTableSum v S.allocation Finset.univ)
    ((1 - (n : ℚ) * rho) *
      spernerSelectedTableSum v S.allocation
        (spernerRecordedSlotAgentItems S i))
  unfold spernerRecordedSlotScoreBasisBudget
  omega

/-- A unit price coordinate adds one short signed rank coefficient. -/
theorem sparseRatBits_recordedSlotScore_priceBasis_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (g : Fin m) :
    sparseRatBits
      (spernerRecordedSlotScore v
        (spernerRationalWeight n rho (fun _ => 0))
        (fun h => if h = g then 1 else 0) eps sign S) ≤
      spernerRecordedSlotScoreBasisBudget v rho eps := by
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_priceBasis]
  have hbase := sparseRatBits_mul_spernerSelectedTableSum_le_inputBits
    v S.allocation Finset.univ rho
  have hprice := sparseRatBits_spernerRecordedSlotPriceCoefficient_le
    eps sign S g
  have hdiv : m / n ≤ m := Nat.div_le_self m n
  have hrSize : Nat.size (m / n + 1) ≤ Nat.size (m + 1) :=
    Nat.size_le_size (Nat.add_le_add_right hdiv 1)
  have hsucc := natSize_succ_le m
  have hadd := sparseRatAdd_bits
    (rho * spernerSelectedTableSum v S.allocation Finset.univ)
    (spernerRecordedSlotPriceCoefficient eps sign S g)
  unfold spernerRecordedSlotScoreBasisBudget
  omega

end FairDivision.FE
