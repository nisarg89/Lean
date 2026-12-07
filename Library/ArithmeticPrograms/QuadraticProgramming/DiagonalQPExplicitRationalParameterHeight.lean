import ArithmeticPrograms.QuadraticProgramming.DiagonalQPExplicitRationalParameters
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Explicit heights of the rational QP margin parameters

The margin weight and radius are actual rational values supplied to
later exact optimization routines. We derive closed polynomial height
bounds from one common input height using the already ported rational
arithmetic lemmas. The only local arithmetic bridge is that `min`
selects one of its two operands. The bit-size consequences are stated
for the registered rational encoding.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding

/-- Taking a minimum does not increase the height beyond the larger
operand bound. -/
theorem qpHeight_min (q r : ℚ) (B C : ℕ)
    (hq : Height q B) (hr : Height r C) :
    Height (min q r) (max B C) := by
  rcases le_total q r with h | h
  · rw [min_eq_left h]
    exact height_mono q hq (le_max_left B C)
  · rw [min_eq_right h]
    exact height_mono r hr (le_max_right B C)

private theorem qpHeight_one : Height (1 : ℚ) 1 := by
  exact height_nat 1 1 le_rfl le_rfl

private theorem qpHeight_two : Height (2 : ℚ) 2 := by
  exact height_nat 2 2 le_rfl (by omega)

private theorem qpHeight_four : Height (4 : ℚ) 4 := by
  exact height_nat 4 4 le_rfl (by omega)

/-- If `epsilon` and `F` have height at most `U`, the executable margin
weight has height at most `8U²`. Positivity is not needed for this
arithmetic bound. -/
theorem diagonalQPMarginWeightQ_height (epsilon F : ℚ) (U : ℕ)
    (hU : 1 ≤ U) (heps : Height epsilon U)
    (hF : Height F U) :
    Height (diagonalQPMarginWeightQ epsilon F) (8 * U ^ 2) := by
  have hF1 : Height (F + 1) (2 * U) := by
    simpa using height_add F 1 U 1 hF qpHeight_one
  have hden : Height (4 * (F + 1)) (8 * U) := by
    convert height_mul (4 : ℚ) (F + 1) 4 (2 * U)
      qpHeight_four hF1 using 1 <;> ring
  have hquot : Height (epsilon / (4 * (F + 1)))
      (8 * U ^ 2) := by
    convert height_div epsilon (4 * (F + 1)) U (8 * U)
      heps hden using 1 <;> ring
  have hmin := qpHeight_min 1
    (epsilon / (4 * (F + 1))) 1 (8 * U ^ 2)
    qpHeight_one hquot
  have hU2 : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U (by omega)
  have hbound : 1 ≤ 8 * U ^ 2 := by omega
  simpa [diagonalQPMarginWeightQ, max_eq_right hbound] using hmin

/-- The rational coordinate radius has height at most `32U⁵` when all
seven rational inputs and the dimension have height/size at most `U`. -/
theorem diagonalQPMarginRadiusQ_height (d : ℕ)
    (epsilon sigma F H B Q C : ℚ) (U : ℕ)
    (hU : 1 ≤ U) (hd : d ≤ U)
    (heps : Height epsilon U) (hsigma : Height sigma U)
    (hF : Height F U) (hH : Height H U)
    (hB : Height B U) (hQ : Height Q U)
    (hC : Height C U) :
    Height (diagonalQPMarginRadiusQ d epsilon sigma F H B Q C)
      (32 * U ^ 5) := by
  let θ := diagonalQPMarginWeightQ epsilon F
  let K := Q * (2 * B) + C
  have hθ : Height θ (8 * U ^ 2) :=
    diagonalQPMarginWeightQ_height epsilon F U hU heps hF
  have hθσ : Height (θ * sigma) (8 * U ^ 3) := by
    convert height_mul θ sigma (8 * U ^ 2) U hθ hsigma
      using 1 <;> ring
  have hH1 : Height (H + 1) (2 * U) := by
    simpa using height_add H 1 U 1 hH qpHeight_one
  have hfirst : Height (θ * sigma / (H + 1))
      (16 * U ^ 4) := by
    convert height_div (θ * sigma) (H + 1)
      (8 * U ^ 3) (2 * U) hθσ hH1
      using 1 <;> ring
  have h2B : Height (2 * B) (2 * U) := by
    convert height_mul (2 : ℚ) B 2 U qpHeight_two hB
      using 1 <;> ring
  have hQB : Height (Q * (2 * B)) (2 * U ^ 2) := by
    convert height_mul Q (2 * B) U (2 * U) hQ h2B
      using 1 <;> ring
  have hK : Height K (4 * U ^ 3) := by
    dsimp only [K]
    convert height_add (Q * (2 * B)) C (2 * U ^ 2) U
      hQB hC using 1 <;> ring
  have hK1 : Height (K + 1) (8 * U ^ 3) := by
    convert height_add K 1 (4 * U ^ 3) 1 hK
      qpHeight_one using 1 <;> ring
  have hdq : Height (d : ℚ) U :=
    height_nat d U hd hU
  have hd1 : Height ((d : ℚ) + 1) (2 * U) := by
    simpa using height_add (d : ℚ) 1 U 1 hdq qpHeight_one
  have h2d : Height (2 * ((d : ℚ) + 1)) (4 * U) := by
    convert height_mul (2 : ℚ) ((d : ℚ) + 1)
      2 (2 * U) qpHeight_two hd1 using 1 <;> ring
  have hden : Height (2 * ((d : ℚ) + 1) * (K + 1))
      (32 * U ^ 4) := by
    convert height_mul (2 * ((d : ℚ) + 1))
      (K + 1) (4 * U) (8 * U ^ 3)
      h2d hK1 using 1 <;> ring
  have hsecond : Height
      (epsilon / (2 * ((d : ℚ) + 1) * (K + 1)))
      (32 * U ^ 5) := by
    convert height_div epsilon
      (2 * ((d : ℚ) + 1) * (K + 1))
      U (32 * U ^ 4) heps hden using 1 <;> ring
  have hmin := qpHeight_min (θ * sigma / (H + 1))
    (epsilon / (2 * ((d : ℚ) + 1) * (K + 1)))
    (16 * U ^ 4) (32 * U ^ 5) hfirst hsecond
  have hpow : U ^ 4 ≤ U ^ 5 := by
    calc
      U ^ 4 = U ^ 4 * 1 := by omega
      _ ≤ U ^ 4 * U := Nat.mul_le_mul_left _ hU
      _ = U ^ 5 := by ring
  have hsmall : 16 * U ^ 4 ≤ 32 * U ^ 5 := by
    have := Nat.mul_le_mul_left 16 hpow
    omega
  have hmin' : Height
      (min (θ * sigma / (H + 1))
        (epsilon / (2 * ((d : ℚ) + 1) * (K + 1))))
      (32 * U ^ 5) := by
    simpa only [max_eq_right hsmall] using hmin
  have houter := qpHeight_min 1
    (min (θ * sigma / (H + 1))
      (epsilon / (2 * ((d : ℚ) + 1) * (K + 1))))
    1 (32 * U ^ 5) qpHeight_one hmin'
  have hU5 : 1 ≤ U ^ 5 := Nat.one_le_pow 5 U (by omega)
  have hbound : 1 ≤ 32 * U ^ 5 := by omega
  simpa [diagonalQPMarginRadiusQ, θ, K,
    max_eq_right hbound] using houter

/-- The certified numerator/denominator bound yields a linear bound in
`Nat.size U` for the registered margin-weight encoding. -/
theorem diagonalQPMarginWeightQ_bitSize (epsilon F : ℚ) (U : ℕ)
    (hU : 1 ≤ U) (heps : Height epsilon U)
    (hF : Height F U) :
    bitSize (encodeRational (diagonalQPMarginWeightQ epsilon F)) ≤
      14 + 4 * U.size := by
  have hh := height_encoding _ _
    (diagonalQPMarginWeightQ_height epsilon F U hU heps hF)
  have hs := size_mul_le 8 (U ^ 2)
  have hp := size_pow_le U 2
  have h8 : Nat.size 8 = 4 := by decide
  omega

/-- The radius encoding likewise has linear bit length in the common
input height's bit length, despite the fifth-power height bound. -/
theorem diagonalQPMarginRadiusQ_bitSize (d : ℕ)
    (epsilon sigma F H B Q C : ℚ) (U : ℕ)
    (hU : 1 ≤ U) (hd : d ≤ U)
    (heps : Height epsilon U) (hsigma : Height sigma U)
    (hF : Height F U) (hH : Height H U)
    (hB : Height B U) (hQ : Height Q U)
    (hC : Height C U) :
    bitSize (encodeRational
      (diagonalQPMarginRadiusQ d epsilon sigma F H B Q C)) ≤
      18 + 10 * U.size := by
  have hh := height_encoding _ _
    (diagonalQPMarginRadiusQ_height d epsilon sigma F H B Q C U
      hU hd heps hsigma hF hH hB hQ hC)
  have hs := size_mul_le 32 (U ^ 5)
  have hp := size_pow_le U 5
  have h32 : Nat.size 32 = 6 := by decide
  omega

end FairDivision.Optimization
