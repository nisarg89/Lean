import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineClampedCornerField
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineCornerLipschitz
import Mathlib.Tactic

/-!
# Global rational primitive bounds for the denominator-clamped corner

These estimates do not require either query to be in the active shell or
in the true corner wedge. They use the positive H/2 denominator clamp and
finite affine offset bounds. Unlike the active-piece estimates, they are
therefore suitable for whole-cube branch gluing. All constants are explicit
rational polynomials in the direction/query bounds and 1/H.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ClampedCornerEstimates

open ThreeShellField

/-- The clamp preserves the affine denominator error bound. -/
theorem denominator_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H δ : ℚ)
    (hδ : 0 ≤ δ)
    (hIn : |RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H| ≤ 2 * δ)
    (hOut : |RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H| ≤ 2 * δ) :
    |ClampedCornerField.clampedDenominator vertex incoming outgoing x H -
      ClampedCornerField.clampedDenominator vertex incoming outgoing y H| ≤ 4 * δ := by
  have hSum : |ClampedCornerField.denominator vertex incoming outgoing x H -
      ClampedCornerField.denominator vertex incoming outgoing y H| ≤ 4 * δ := by
    have hIdentity : ClampedCornerField.denominator vertex incoming outgoing x H -
        ClampedCornerField.denominator vertex incoming outgoing y H =
        (RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H) +
        (RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H) := by
      dsimp [ClampedCornerField.denominator]
      ring
    rw [hIdentity]
    exact (abs_add_le _ _).trans (by linarith)
  have hMax := abs_max_sub_max_le_max (H / 2)
    (ClampedCornerField.denominator vertex incoming outgoing x H) (H / 2)
    (ClampedCornerField.denominator vertex incoming outgoing y H)
  have hMaxBound : |ClampedCornerField.clampedDenominator vertex incoming outgoing x H -
      ClampedCornerField.clampedDenominator vertex incoming outgoing y H| ≤
      |ClampedCornerField.denominator vertex incoming outgoing x H - ClampedCornerField.denominator vertex incoming outgoing y H| := by
    change |max (H / 2) (ClampedCornerField.denominator vertex incoming outgoing x H) -
      max (H / 2) (ClampedCornerField.denominator vertex incoming outgoing y H)| ≤ _
    have hAbs : max 0 |ClampedCornerField.denominator vertex incoming outgoing x H -
        ClampedCornerField.denominator vertex incoming outgoing y H| = _ :=
      max_eq_right (abs_nonneg _)
    simpa only [sub_self, abs_zero, hAbs] using hMax
  exact hMaxBound.trans hSum

/-- A bound on the outgoing offset gives a global bound on the clamped
alpha, even at points outside the actual corner wedge. -/
theorem alpha_bound {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H Q : ℚ)
    (hH : 0 < H) (hQ : 0 ≤ Q) (hOut : |RationalCornerCut.outgoingOffset vertex outgoing x H| ≤ Q) :
    |ClampedCornerField.alpha vertex incoming outgoing x H| ≤ 2 * Q / H := by
  let d := ClampedCornerField.clampedDenominator vertex incoming outgoing x H
  have hd : 0 < d := ClampedCornerField.clampedDenominator_positive vertex incoming outgoing x H hH
  have hHalf : H / 2 ≤ d := ClampedCornerField.clampedDenominator_half_lower vertex incoming outgoing x H
  have hProduct : |ClampedCornerField.alpha vertex incoming outgoing x H| * d =
      |RationalCornerCut.outgoingOffset vertex outgoing x H| := by
    rw [ClampedCornerField.alpha, abs_div, abs_of_pos hd, div_mul_cancel₀ _ (ne_of_gt hd)]
  have hLower := mul_le_mul_of_nonneg_left hHalf (abs_nonneg (ClampedCornerField.alpha vertex incoming outgoing x H))
  apply (le_div_iff₀ hH).mpr
  nlinarith

/-- Global clamped-ratio error with arbitrary bounded ratio magnitude A.
The true-wedge case A=1 recovers the earlier 12δ/H estimate. -/
theorem alpha_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H A δ : ℚ)
    (hH : 0 < H) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hIn : |RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H| ≤ 2 * δ)
    (hOut : |RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H| ≤ 2 * δ)
    (hAlphaY : |ClampedCornerField.alpha vertex incoming outgoing y H| ≤ A) :
    |ClampedCornerField.alpha vertex incoming outgoing x H - ClampedCornerField.alpha vertex incoming outgoing y H| ≤
      ((4 + 8 * A) / H) * δ := by
  let ox := RationalCornerCut.outgoingOffset vertex outgoing x H
  let oy := RationalCornerCut.outgoingOffset vertex outgoing y H
  let dx := ClampedCornerField.clampedDenominator vertex incoming outgoing x H
  let dy := ClampedCornerField.clampedDenominator vertex incoming outgoing y H
  let ax := ClampedCornerField.alpha vertex incoming outgoing x H
  let ay := ClampedCornerField.alpha vertex incoming outgoing y H
  have hdx : 0 < dx := ClampedCornerField.clampedDenominator_positive vertex incoming outgoing x H hH
  have hdy : 0 < dy := ClampedCornerField.clampedDenominator_positive vertex incoming outgoing y H hH
  have hD : |dx - dy| ≤ 4 * δ := denominator_close vertex incoming outgoing x y H δ hδ hIn hOut
  have hIdentity : (ax - ay) * dx = (ox - oy) - ay * (dx - dy) :=
    CornerLipschitz.quotient_difference_identity ox oy dx dy (ne_of_gt hdx) (ne_of_gt hdy)
  have hBound : |ax - ay| * dx ≤ (2 + 4 * A) * δ := by
    calc
      _ = |(ax - ay) * dx| := by rw [abs_mul, abs_of_pos hdx]
      _ = |(ox - oy) - ay * (dx - dy)| := by rw [hIdentity]
      _ ≤ |ox - oy| + |ay| * |dx - dy| := by simpa only [abs_mul] using abs_sub (ox - oy) (ay * (dx - dy))
      _ ≤ 2 * δ + A * (4 * δ) := add_le_add hOut (mul_le_mul hAlphaY hD (abs_nonneg _) hA)
      _ = (2 + 4 * A) * δ := by ring
  have hHalf : H / 2 ≤ dx := ClampedCornerField.clampedDenominator_half_lower vertex incoming outgoing x H
  have hLower := mul_le_mul_of_nonneg_left hHalf (abs_nonneg (ax - ay))
  have hRight : ((4 + 8 * A) / H) * δ = ((4 + 8 * A) * δ) / H := by ring
  change |ax - ay| ≤ ((4 + 8 * A) / H) * δ
  rw [hRight]
  apply (le_div_iff₀ hH).mpr
  nlinarith

/-- Explicit-parameter velocity differences share the same normalized
coordinate proof as the original computed-ratio routine. -/
theorem velocityAt_close {D : ℕ} (incoming outgoing : Fin D → ℚ) (a b speed A : ℚ)
    (hSpeed : 0 ≤ speed) (hA : 0 ≤ A) (hab : |a - b| ≤ A) (i : Fin D)
    (hIn : |incoming i / squareNorm incoming| ≤ 2) (hOut : |outgoing i / squareNorm outgoing| ≤ 2) :
    |ClampedCornerField.velocityAt incoming outgoing a speed i -
      ClampedCornerField.velocityAt incoming outgoing b speed i| ≤ 4 * speed * A := by
  have hIdentity : ClampedCornerField.velocityAt incoming outgoing a speed i -
      ClampedCornerField.velocityAt incoming outgoing b speed i =
      speed * (a - b) * (incoming i / squareNorm incoming - outgoing i / squareNorm outgoing) := by
    dsimp [ClampedCornerField.velocityAt, blend]
    ring
  have hDirections : |incoming i / squareNorm incoming - outgoing i / squareNorm outgoing| ≤ 4 :=
    (abs_sub _ _).trans (by linarith)
  rw [hIdentity, abs_mul, abs_mul, abs_of_nonneg hSpeed]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hab hSpeed) hDirections (abs_nonneg _) (mul_nonneg hSpeed hA)
  nlinarith

/-- An arbitrary bounded alpha gives a polynomial velocity bound even
outside the actual wedge, which the active-piece proof did not require. -/
theorem velocityAt_bound {D : ℕ} (incoming outgoing : Fin D → ℚ) (a speed A : ℚ)
    (hSpeed : 0 ≤ speed) (hA : 0 ≤ A) (ha : |a| ≤ A) (i : Fin D)
    (hIn : |incoming i / squareNorm incoming| ≤ 2) (hOut : |outgoing i / squareNorm outgoing| ≤ 2) :
    |ClampedCornerField.velocityAt incoming outgoing a speed i| ≤ speed * (2 + 4 * A) := by
  have hOne : |1 - a| ≤ 1 + A := (abs_sub _ _).trans (by norm_num; linarith)
  have hIdentity : ClampedCornerField.velocityAt incoming outgoing a speed i =
      speed * (a * (incoming i / squareNorm incoming) + (1 - a) * (outgoing i / squareNorm outgoing)) := by
    dsimp [ClampedCornerField.velocityAt, blend]
    ring
  rw [hIdentity, abs_mul, abs_of_nonneg hSpeed]
  apply mul_le_mul_of_nonneg_left _ hSpeed
  calc
    _ ≤ |a| * |incoming i / squareNorm incoming| + |1 - a| * |outgoing i / squareNorm outgoing| := by
      simpa only [abs_mul] using abs_add_le (a * (incoming i / squareNorm incoming)) ((1 - a) * (outgoing i / squareNorm outgoing))
    _ ≤ A * 2 + (1 + A) * 2 := add_le_add (mul_le_mul ha hIn (abs_nonneg _) hA)
      (mul_le_mul hOne hOut (abs_nonneg _) (by linarith))
    _ = 2 + 4 * A := by ring

/-- Explicit-parameter normal differences need no active-shell premise. -/
theorem normalAt_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H a b A δ : ℚ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hab : |a - b| ≤ A)
    (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin D) (hDirections : |incoming i + outgoing i| ≤ 2) :
    |ClampedCornerField.normalAt vertex incoming outgoing x H a i -
      ClampedCornerField.normalAt vertex incoming outgoing y H b i| ≤ 2 * H * A + δ := by
  have hIdentity : ClampedCornerField.normalAt vertex incoming outgoing x H a i -
      ClampedCornerField.normalAt vertex incoming outgoing y H b i =
      -H * (a - b) * (incoming i + outgoing i) - (x i - y i) := by
    dsimp [ClampedCornerField.normalAt, ClampedCornerField.pointAt, OrthogonalProjection.difference]
    ring
  rw [hIdentity]
  have hFirst : |-H * (a - b) * (incoming i + outgoing i)| ≤ 2 * H * A := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hH]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hab hH) hDirections (abs_nonneg _) (mul_nonneg hH hA)
    nlinarith
  exact (abs_sub _ _).trans (add_le_add hFirst (hClose i))

/-- Cube/query/vertex and direction coordinate bounds give a literal
whole-cube normal bound for arbitrary bounded alpha. -/
theorem normalAt_bound {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H a A : ℚ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (ha : |a| ≤ A) (i : Fin D)
    (hVertex : |vertex i| ≤ 1) (hQuery : |x i| ≤ 1)
    (hIncoming : |incoming i| ≤ 1) (hOutgoing : |outgoing i| ≤ 1) :
    |ClampedCornerField.normalAt vertex incoming outgoing x H a i| ≤ 2 + H * (1 + 2 * A) := by
  have hOne : |1 - a| ≤ 1 + A := (abs_sub _ _).trans (by norm_num; linarith)
  have hIn : |H * a * incoming i| ≤ H * A := by
    rw [abs_mul, abs_mul, abs_of_nonneg hH]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left ha hH) hIncoming (abs_nonneg _) (mul_nonneg hH hA)
    simpa only [mul_one] using h
  have hOut : |H * (1 - a) * outgoing i| ≤ H * (1 + A) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hH]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hOne hH) hOutgoing (abs_nonneg _) (by positivity : 0 ≤ H * (1 + A))
    simpa only [mul_one] using h
  have hIdentity : ClampedCornerField.normalAt vertex incoming outgoing x H a i =
      (vertex i - H * a * incoming i + H * (1 - a) * outgoing i) - x i := rfl
  rw [hIdentity]
  have hFirst := (abs_sub (vertex i) (H * a * incoming i)).trans
    (add_le_add hVertex hIn)
  have hSecond := (abs_add_le (vertex i - H * a * incoming i)
    (H * (1 - a) * outgoing i)).trans (add_le_add hFirst hOut)
  have hThird := (abs_sub
    (vertex i - H * a * incoming i + H * (1 - a) * outgoing i) (x i)).trans
    (add_le_add hSecond hQuery)
  nlinarith

end ClampedCornerEstimates
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
