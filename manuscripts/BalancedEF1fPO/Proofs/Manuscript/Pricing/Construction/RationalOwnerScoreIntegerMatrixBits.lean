import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreIntegerMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalTableInputBits
import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-!
# Input-length bounds for the integerized owner-score matrix

The uniform cleared-value bound and every owner-score integer coefficient
have binary length linear in the sum of the original rational input entry
lengths. This bounds input/output sizes of the small determinant systems;
operation counts and rational Cramer residuals are handled separately.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The maximum magnitude of all denominator-cleared values has binary
length at most the original entrywise rational input size, up to a factor two. -/
theorem natSize_rationalTableValueBound_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Nat.size (rationalTableValueBound v) ≤
      1 + 2 * rationalTableInputBits v := by
  let K := 1 + 2 * rationalTableInputBits v
  let f : Fin n × Fin m → ℕ :=
    fun p => (rationalTableNum v p.1 p.2).natAbs
  have hentry (p : Fin n × Fin m) : f p < 2 ^ K := by
    have hs : Nat.size (f p) ≤ K := by
      exact natSize_rationalTableNum_le_inputBits v p.1 p.2
    exact (Nat.lt_size_self (f p)).trans_le
      (Nat.pow_le_pow_right (by decide) hs)
  have hsup : (Finset.univ.sup f) < 2 ^ K := by
    have hle : (Finset.univ.sup f) ≤ 2 ^ K - 1 := by
      apply Finset.sup_le_iff.mpr
      intro p _
      have hp := hentry p
      omega
    have hpow : 0 < 2 ^ K := pow_pos (by decide) _
    omega
  have h1 : 1 < 2 ^ K := by
    have hK : 1 ≤ K := by dsimp [K]; omega
    have hp : 2 ^ 1 ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by decide) hK
    norm_num at hp
    omega
  apply Nat.size_le.mpr
  simpa only [rationalTableValueBound, f, K] using
    (max_lt_iff.mpr ⟨h1, hsup⟩)

/-- The common integer coefficient-height parameter itself has binary
length linear in the original rational input table size. -/
theorem natSize_ownerScoreIntegerHeight_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Nat.size (2 * (rationalTableValueBound v + 1)) ≤
      4 + 2 * rationalTableInputBits v := by
  let B := rationalTableValueBound v
  have hmul := natSize_mul_le 2 (B + 1)
  have hsucc := natSize_succ_le B
  have hB := natSize_rationalTableValueBound_le_inputBits v
  have htwo : Nat.size 2 = 2 := by decide
  dsimp [B] at hmul hsucc hB
  omega

/-- Every integerized compact Pareto-test coefficient has binary length
linear in the original rational table's entrywise bit size. -/
theorem ownerScoreIntegerizedCoeff_bits_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (row : OwnerScoreProgramRow n m) (col : Fin n ⊕ Fin n) :
    Nat.size (ownerScoreIntegerCoeff (rationalTableNum v) A row col).natAbs ≤
      4 + 2 * rationalTableInputBits v := by
  let B := rationalTableValueBound v
  have hcoeff := ownerScoreIntegerizedCoeff_bits_le v A row col
  have hmul := natSize_mul_le 2 (B + 1)
  have hsucc := natSize_succ_le B
  have hB := natSize_rationalTableValueBound_le_inputBits v
  change Nat.size (ownerScoreIntegerCoeff (rationalTableNum v) A row col).natAbs ≤
    4 + 2 * rationalTableInputBits v
  dsimp [B] at hmul hsucc hB
  have htwo : Nat.size 2 = 2 := by decide
  omega

end FairDivision.FE
