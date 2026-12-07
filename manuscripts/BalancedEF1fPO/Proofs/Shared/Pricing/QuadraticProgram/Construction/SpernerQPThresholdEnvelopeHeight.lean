import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPThresholdRationalRadius
import ArithmeticPrograms.QuadraticProgramming.DiagonalQPExplicitRationalParameterHeight
import Mathlib.Tactic

/-!
# Polynomial height of the FE threshold ball radius

The general rational margin theorem already bounds the radius once all of
its inputs have a common height.  Here the FE objective envelope is reduced
to the input height.  This source is staged for a focused build and audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

private theorem height_abs_local (q : ℚ) (H : ℕ)
    (hq : Height q H) : Height |q| H := by
  rcases le_total 0 q with h | h
  · simpa only [abs_of_nonneg h] using hq
  · simpa only [abs_of_nonpos h] using height_neg q H hq

private theorem height_max_local (q r : ℚ) (H : ℕ)
    (hq : Height q H) (hr : Height r H) :
    Height (max q r) H := by
  rcases le_total q r with h | h
  · simpa only [max_eq_right h] using hr
  · simpa only [max_eq_left h] using hq

/-- A rational height also bounds the numerical magnitude. This is the
small bridge from input bit height to the natural coordinate box. -/
theorem spernerQP_abs_le_height (q : ℚ) (H : ℕ)
    (hq : Height q H) : |q| ≤ (H : ℚ) := by
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hden1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hqnum : |q| ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← q.num_div_den]
    rw [abs_div, abs_of_nonneg (le_of_lt hden), ← hnum]
    apply (div_le_iff₀ hden).mpr
    simpa using mul_le_mul_of_nonneg_left hden1
      (Nat.cast_nonneg q.num.natAbs)
  exact hqnum.trans (by exact_mod_cast hq.1)

/-- The FE envelope has height polynomial in one common height for the
regularization parameter and strict-point box parameter. -/
theorem spernerQPThresholdBallEnvelope_height (n m : ℕ)
    (lam V : ℚ) (H : ℕ) (hH : 1 ≤ H)
    (hd : spernerQPVarCount n m ≤ H) (hm : m ≤ H)
    (hlam : Height lam H) (hV : Height V H) :
    Height (spernerQPThresholdBallEnvelope n m lam V)
      (8192 * H ^ 6) := by
  let d := spernerQPVarCount n m
  let B : ℚ := (4 * V + 1) + 1
  let Q : ℚ := |lam|
  let C : ℚ := max (((m / n : ℕ) : ℚ)) 1
  have hfour : Height (4 : ℚ) 4 :=
    height_nat 4 4 le_rfl (by omega)
  have hone : Height (1 : ℚ) 1 :=
    height_nat 1 1 le_rfl le_rfl
  have h4V : Height (4 * V) (4 * H) :=
    height_mul 4 V 4 H hfour hV
  have h4V1 : Height (4 * V + 1) (8 * H) := by
    convert height_add (4 * V) 1 (4 * H) 1 h4V hone using 1 <;> ring
  have hB : Height B (16 * H) := by
    dsimp only [B]
    convert height_add (4 * V + 1) 1 (8 * H) 1 h4V1 hone
      using 1 <;> ring
  have hQ : Height Q H := by
    dsimp only [Q]
    exact height_abs_local lam H hlam
  have hquota : m / n ≤ H := (Nat.div_le_self m n).trans hm
  have hC : Height C H := by
    dsimp only [C]
    exact height_max_local _ _ H
      (height_nat (m / n) H hquota hH)
      (height_mono 1 hone hH)
  have hB2 : Height (B ^ 2) (256 * H ^ 2) := by
    convert height_pow B (16 * H) 2 hB using 1 <;> ring
  have hQB : Height (Q * B ^ 2) (256 * H ^ 3) := by
    convert height_mul Q (B ^ 2) H (256 * H ^ 2)
      hQ hB2 using 1 <;> ring
  have hCB : Height (C * B) (16 * H ^ 2) := by
    convert height_mul C B H (16 * H) hC hB using 1 <;> ring
  have hsum : Height (Q * B ^ 2 + C * B)
      (8192 * H ^ 5) := by
    convert height_add (Q * B ^ 2) (C * B)
      (256 * H ^ 3) (16 * H ^ 2) hQB hCB using 1 <;> ring
  have hdq : Height (d : ℚ) H := height_nat d H hd hH
  change Height ((d : ℚ) * (Q * B ^ 2 + C * B))
    (8192 * H ^ 6)
  convert height_mul (d : ℚ) (Q * B ^ 2 + C * B)
    H (8192 * H ^ 5) hdq hsum using 1 <;> ring

/-- The exact FE radius has a closed polynomial numerator/denominator
height.  The exponent is intentionally explicit for the RAM word bound. -/
theorem spernerQPThresholdBallRadius_height (n m : ℕ)
    (lam V epsilon : ℚ) (H : ℕ) (hH : 1 ≤ H)
    (hd : spernerQPVarCount n m ≤ H) (hm : m ≤ H)
    (hlam : Height lam H) (hV : Height V H)
    (hepsilon : Height epsilon H) :
    Height (spernerQPThresholdBallRadius n m lam V epsilon)
      (32 * (8192 * H ^ 6) ^ 5) := by
  let d := spernerQPVarCount n m
  let B : ℚ := (4 * V + 1) + 1
  let Q : ℚ := |lam|
  let C : ℚ := max (((m / n : ℕ) : ℚ)) 1
  let U := 8192 * H ^ 6
  have hpow5 : 1 ≤ H ^ 5 := Nat.one_le_pow 5 H (by omega)
  have hpow6 : H ≤ H ^ 6 := by
    calc
      H = H * 1 := by omega
      _ ≤ H * H ^ 5 := Nat.mul_le_mul_left H hpow5
      _ = H ^ 6 := by ring
  have hHU : H ≤ U := by dsimp [U]; omega
  have hBU : 16 * H ≤ U := by dsimp [U]; omega
  have h4U : 4 ≤ U := by dsimp [U]; omega
  have hU : 1 ≤ U := by omega
  have hdU : d ≤ U := hd.trans hHU
  have hfour : Height (4 : ℚ) 4 :=
    height_nat 4 4 le_rfl (by omega)
  have hone : Height (1 : ℚ) 1 :=
    height_nat 1 1 le_rfl le_rfl
  have h4V : Height (4 * V) (4 * H) :=
    height_mul 4 V 4 H hfour hV
  have h4V1 : Height (4 * V + 1) (8 * H) := by
    convert height_add (4 * V) 1 (4 * H) 1 h4V hone using 1 <;> ring
  have hB : Height B U := by
    apply height_mono B (C := U)
    · dsimp only [B]
      convert height_add (4 * V + 1) 1 (8 * H) 1 h4V1 hone
        using 1 <;> ring
    · calc
        2 * (8 * H) * 1 = 16 * H := by ring
        _ ≤ U := hBU
  have hQ : Height Q U :=
    height_mono Q (height_abs_local lam H hlam) hHU
  have hquota : m / n ≤ H := (Nat.div_le_self m n).trans hm
  have hC : Height C U := by
    apply height_mono C (C := U)
    · dsimp only [C]
      exact height_max_local _ _ H
        (height_nat (m / n) H hquota hH)
        (height_mono 1 hone hH)
    · exact hHU
  have hF : Height (spernerQPThresholdBallEnvelope n m lam V) U :=
    spernerQPThresholdBallEnvelope_height n m lam V H hH hd hm hlam hV
  have hdim : Height (d : ℚ) U :=
    height_nat d U hdU hU
  have hsigma : Height (1 / 4 : ℚ) U := by
    apply height_mono (1 / 4 : ℚ) (C := U)
    · exact height_div 1 4 1 4 hone hfour
    · exact h4U
  have hepsU : Height epsilon U := height_mono epsilon hepsilon hHU
  change Height (diagonalQPMarginRadiusQ d epsilon (1 / 4)
    (spernerQPThresholdBallEnvelope n m lam V)
    (d : ℚ) B Q C) (32 * U ^ 5)
  exact diagonalQPMarginRadiusQ_height d epsilon (1 / 4)
    (spernerQPThresholdBallEnvelope n m lam V) (d : ℚ)
    B Q C U hU hdU hepsU hsigma hF hdim hB hQ hC

/-- In particular, the radius denominator occupies only linear space in
the binary length of the common input height. -/
theorem spernerQPThresholdBallRadius_den_size_le (n m : ℕ)
    (lam V epsilon : ℚ) (H : ℕ) (hH : 1 ≤ H)
    (hd : spernerQPVarCount n m ≤ H) (hm : m ≤ H)
    (hlam : Height lam H) (hV : Height V H)
    (hepsilon : Height epsilon H) :
    Nat.size (spernerQPThresholdBallRadius n m lam V epsilon).den ≤
      82 + 30 * H.size := by
  have hh := spernerQPThresholdBallRadius_height n m lam V epsilon H
    hH hd hm hlam hV hepsilon
  have hden := Nat.size_le_size hh.2
  have houter := size_mul_le 32 ((8192 * H ^ 6) ^ 5)
  have hpowouter := size_pow_le (8192 * H ^ 6) 5
  have hinner := size_mul_le 8192 (H ^ 6)
  have hpowinner := size_pow_le H 6
  have h32 : Nat.size 32 = 6 := by decide
  have h8192 : Nat.size 8192 = 14 := by decide
  omega

/-- The dyadic exponent used by the normalized FE search has an explicit
linear bound in the radius-input height's bit length. -/
theorem spernerQPThresholdBallExponent_polynomial (n m B : ℕ)
    (lam V epsilon : ℚ) (H : ℕ) (hH : 1 ≤ H)
    (hd : spernerQPVarCount n m ≤ H) (hm : m ≤ H)
    (hlam : Height lam H) (hV : Height V H)
    (hepsilon : Height epsilon H) :
    spernerQPThresholdBallExponent n m B lam V epsilon ≤
      84 + Nat.size
        (Lax109476Proofs.NormalizedFeasibility.outerScale
          (spernerQPVarCount n m) B) + 30 * H.size := by
  have hbase := spernerQPThresholdBallExponent_size_le
    n m B lam V epsilon
  have hden := spernerQPThresholdBallRadius_den_size_le
    n m lam V epsilon H hH hd hm hlam hV hepsilon
  omega

end FairDivision.FE
