import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGramGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormGramBits

/-!
# A uniform integer-LP gap independent of the selected basic solution

The selected positive support has cardinality at most the equality-row count.
This replaces the support-dependent Gram denominator by a single denominator
for every basic solution of the same system, the form needed by computational
KKM's exact-zero recovery step.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every positive coordinate of a basic feasible integer LP solution is
bounded below by a denominator depending only on row count and coefficient
bound, not on the selected support. -/
theorem positive_basic_integer_standard_coordinate_ge_uniform {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (B : ℕ)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x)
    (hj : 0 < x j) :
    1 / ((r.factorial : ℚ) * (r * B ^ 2 + 1 : ℕ) ^ r) ≤ x j := by
  let k := (standardPositiveSupport x).card
  let M := r * B ^ 2 + 1
  have hk : k ≤ r := basic_positiveSupport_card_le_rows
    (A.map (Int.castRingHom ℚ)) x hbasic
  have hM : 0 < M := Nat.succ_pos _
  have hnat : k.factorial * M ^ k ≤ r.factorial * M ^ r :=
    Nat.mul_le_mul (Nat.factorial_le hk)
      (Nat.pow_le_pow_right hM hk)
  have hrat : ((k.factorial : ℚ) * (M : ℚ) ^ k) ≤
      (r.factorial : ℚ) * (M : ℚ) ^ r := by
    exact_mod_cast hnat
  have hdenpos : (0 : ℚ) < (k.factorial : ℚ) * (M : ℚ) ^ k := by
    have hMq : (0 : ℚ) < M := by exact_mod_cast hM
    positivity
  have hgap := positive_basic_integer_standard_coordinate_ge
    A b x j B hentry hfeasible hbasic hj
  exact (one_div_le_one_div_of_le hdenpos hrat).trans
    (by simpa [k, M] using hgap)

/-- Uniform zero-or-gap form for a distinguished nonnegative LP variable. -/
theorem basic_integer_standard_coordinate_zero_or_ge_uniform {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → ℚ) (j : Fin c) (B : ℕ)
    (hentry : ∀ i l, |A i l| ≤ (B : ℤ))
    (hfeasible : StandardFeasible
      (A.map (Int.castRingHom ℚ)) (fun i => (b i : ℚ)) x)
    (hbasic : IsBasicStandardSolution (A.map (Int.castRingHom ℚ)) x) :
    x j = 0 ∨
      1 / ((r.factorial : ℚ) * (r * B ^ 2 + 1 : ℕ) ^ r) ≤ x j := by
  by_cases hj : 0 < x j
  · exact Or.inr <|
      positive_basic_integer_standard_coordinate_ge_uniform
        A b x j B hentry hfeasible hbasic hj
  · exact Or.inl (le_antisymm (le_of_not_gt hj) (hfeasible.1 j))

/-- The uniform denominator itself has an explicit polynomial binary length. -/
theorem natSize_uniformGramDenominator_le (r B : ℕ) :
    Nat.size (r.factorial * (r * B ^ 2 + 1) ^ r) ≤
      2 + r * (r + (2 + Nat.size r + 2 * Nat.size B)) :=
  natSize_gramDenominator_le r r B

end FairDivision.FE
