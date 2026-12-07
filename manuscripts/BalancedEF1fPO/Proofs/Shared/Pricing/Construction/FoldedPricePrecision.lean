import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedAccuracyBits
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTFullBudgetByBits

/-! The folded LP attains the original strict classifier precision using a
number of rows polynomial in the instance dimensions and the bit height. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedPricePrecision
open SpernerQPSelectedAccuracyHeight
open Lax109476Proofs.RationalSizeBounds

def depth (n m H : ℕ) : ℕ :=
  (4 * H^2 * (n+m) * (resolutionHeight n m H)^2).size

theorem depth_bound (n m H : ℕ) :
    depth n m H ≤ 60 + 8 * SpernerQPKKTFullBudgetByBits.budgetByBits n m H.size +
      26 * H.size + (n+m).size := by
  let R := resolutionHeight n m H
  have hR : R.size ≤ 25 + 4 * SpernerQPKKTFullBudgetByBits.budgetByBits n m H.size +
      12 * H.size := SpernerQPSelectedAccuracyBits.resolutionHeight_size_le n m H
  have h1 := size_mul_le 4 (H^2)
  have h2 := size_mul_le (4 * H^2) (n+m)
  have h3 := size_mul_le (4 * H^2 * (n+m)) (R^2)
  have h4 := size_pow_le H 2
  have h5 := size_pow_le R 2
  have hsize : Nat.size 4 = 3 := by decide
  change (4 * H^2 * (n+m) * R^2).size ≤ _
  omega

theorem strict_gap (n m H : ℕ) (hH : 1 ≤ H) {M lam : ℚ}
    (hM : 0 ≤ M) (hMH : M ≤ H) (hlam : 0 < lam) :
    4 * lam * M^2 * (n + m : ℚ) * (1/4 : ℚ)^(depth n m H) <
      lam * (spernerQPSelectedActiveResolutionEta n m H)^2 := by
  let R := resolutionHeight n m H
  let T := 4 * H ^ 2 * (n+m) * R^2
  let k := depth n m H
  have hR : 0 < R := by
    dsimp [R, resolutionHeight, spernerQPKKTSelectedFullCoordinateDenCap]
    positivity
  have heta : spernerQPSelectedActiveResolutionEta n m H = 1 / (R : ℚ) := by
    simp [spernerQPSelectedActiveResolutionEta, spernerQPActiveResolutionEta,
      R, resolutionHeight, div_eq_mul_inv, mul_inv_rev]
    ring
  have hR' : (0 : ℚ) < R := by exact_mod_cast hR
  have hpow : (T : ℚ) < (4 : ℚ)^k := by
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
      (by norm_num : (2 : ℚ) ≤ 4) k)
    exact_mod_cast Nat.lt_size_self T
  have hdim : (0 : ℚ) ≤ n + m := by positivity
  have hrad := mul_le_mul_of_nonneg_right (sq_le_sq₀ hM (by positivity : (0:ℚ) ≤ H) |>.mpr hMH) hdim
  have hnum : 4 * M^2 * (n + m : ℚ) * (R : ℚ)^2 < (4 : ℚ)^k := by
    apply lt_of_le_of_lt _ hpow
    dsimp only [T]
    push_cast
    have := mul_le_mul_of_nonneg_right hrad (sq_nonneg (R : ℚ))
    linarith
  have hgap : 4 * M^2 * (n + m : ℚ) * (1/4 : ℚ)^k < (1 / (R : ℚ))^2 := by
    rw [div_pow, one_pow, div_pow, one_pow, mul_one_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using hnum
  rw [heta]
  calc
    _ = lam * (4 * M^2 * (n + m : ℚ) * (1/4 : ℚ)^k) := by ring
    _ < _ := mul_lt_mul_of_pos_left hgap hlam

end FairDivision.FE.MixedManna.FoldedPricePrecision
