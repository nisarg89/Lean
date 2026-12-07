import Lax109476Proofs.RationalSizeBounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# A dyadic radius below a positive rational margin

The ellipsoid search uses inverse powers of two. A positive rational radius
is at least the reciprocal of its denominator, so the binary length of a
simple denominator product supplies a dyadic radius inside the original
coordinate ball. The stronger polynomial encoding estimate is separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A positive reduced rational is at least the reciprocal of its natural
denominator. -/
theorem reciprocal_den_le_positive_rat (δ : ℚ) (hδ : 0 < δ) :
    1 / (δ.den : ℝ) ≤ (δ : ℝ) := by
  have hnum : (1 : ℤ) ≤ δ.num := by
    have hp := Rat.num_pos.mpr hδ
    omega
  have hnumQ : (1 : ℚ) ≤ (δ.num : ℚ) := by exact_mod_cast hnum
  have hdenQ : (0 : ℚ) ≤ (δ.den : ℚ) := by
    exact_mod_cast δ.den_pos.le
  have hrat : (1 : ℚ) / (δ.den : ℚ) ≤ δ := by
    calc
      (1 : ℚ) / (δ.den : ℚ) ≤
          (δ.num : ℚ) / (δ.den : ℚ) :=
            div_le_div_of_nonneg_right hnumQ hdenQ
      _ = δ := Rat.num_div_den δ
  have hcast : (((1 : ℚ) / (δ.den : ℚ)) : ℝ) ≤ (δ : ℝ) := by
    exact_mod_cast hrat
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hcast

/-- The positive denominator product from an original-coordinate scale and
rational margin. The factor two also gives the unit-ball smallness bound. -/
def rationalBallDenominator (L : ℕ) (δ : ℚ) : ℕ :=
  2 * L * δ.den

def rationalBallExponent (L : ℕ) (δ : ℚ) : ℕ :=
  Nat.size (rationalBallDenominator L δ)

/-- The exponent needed for the dyadic radius is linear in the binary sizes
of the coordinate scale and the rational denominator. -/
theorem rationalBallExponent_size_le (L : ℕ) (δ : ℚ) :
    rationalBallExponent L δ ≤
      2 + Nat.size L + Nat.size δ.den := by
  have hfirst := Lax109476Proofs.RationalSizeBounds.size_mul_le 2 L
  have hsecond := Lax109476Proofs.RationalSizeBounds.size_mul_le
    (2 * L) δ.den
  have htwo : Nat.size 2 = 2 := by decide
  rw [htwo] at hfirst
  dsimp [rationalBallExponent, rationalBallDenominator]
  omega

/-- The dyadic normalized radius lies inside the positive rational local
radius after undoing a positive integer coordinate scale. -/
theorem rational_dyadic_radius_bound (L : ℕ) (δ : ℚ)
    (hL : 0 < L) (hδ : 0 < δ) :
    ((2 : ℝ) ^ rationalBallExponent L δ)⁻¹ ≤ 1 / 2 ∧
      (L : ℝ) * ((2 : ℝ) ^ rationalBallExponent L δ)⁻¹ ≤ (δ : ℝ) := by
  let D := rationalBallDenominator L δ
  let E := rationalBallExponent L δ
  have hDpos : 0 < D := by
    dsimp [D, rationalBallDenominator]
    positivity
  have hDtwo : 2 ≤ D := by
    have hprod : 1 ≤ L * δ.den := by
      have hp : 0 < L * δ.den := Nat.mul_pos hL δ.den_pos
      omega
    dsimp [D, rationalBallDenominator]
    calc
      2 ≤ 2 * (L * δ.den) := by
        simpa using Nat.mul_le_mul_left 2 hprod
      _ = 2 * L * δ.den := by ring
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hdenreal : (0 : ℝ) < δ.den := by exact_mod_cast δ.den_pos
  have hpow : (0 : ℝ) < 2 ^ E := by positivity
  have hsize : (D : ℝ) ≤ (2 : ℝ) ^ E := by
    exact_mod_cast (Nat.lt_size_self D).le
  have hinv : ((2 : ℝ)^E)⁻¹ ≤ (D : ℝ)⁻¹ :=
    (inv_le_inv₀ hpow hDreal).mpr hsize
  have hsmall : ((2 : ℝ)^E)⁻¹ ≤ 1 / 2 := by
    have htwo : (2 : ℝ) ≤ D := by exact_mod_cast hDtwo
    calc
      ((2 : ℝ)^E)⁻¹ ≤ (D : ℝ)⁻¹ := hinv
      _ ≤ (2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hDreal (by norm_num)).mpr htwo
      _ = 1 / 2 := by norm_num
  have hidentity :
      (L : ℝ) * (D : ℝ)⁻¹ = 1 / (2 * (δ.den : ℝ)) := by
    dsimp [D, rationalBallDenominator]
    push_cast
    field_simp [ne_of_gt hLreal, ne_of_gt hdenreal]
  have hhalf : 1 / (2 * (δ.den : ℝ)) ≤ 1 / (δ.den : ℝ) := by
    have hden : (0 : ℝ) ≤ 1 / (δ.den : ℝ) := by positivity
    calc
      1 / (2 * (δ.den : ℝ)) = (1 / 2) * (1 / (δ.den : ℝ)) := by
        rw [one_div_mul_one_div]
      _ ≤ 1 * (1 / (δ.den : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hden
      _ = 1 / (δ.den : ℝ) := by ring
  constructor
  · simpa only [E, rationalBallExponent] using hsmall
  · calc
      (L : ℝ) * ((2 : ℝ)^rationalBallExponent L δ)⁻¹ ≤
          (L : ℝ) * (D : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hLreal.le
      _ = 1 / (2 * (δ.den : ℝ)) := hidentity
      _ ≤ 1 / (δ.den : ℝ) := hhalf
      _ ≤ (δ : ℝ) := reciprocal_den_le_positive_rat δ hδ

end FairDivision.Optimization
