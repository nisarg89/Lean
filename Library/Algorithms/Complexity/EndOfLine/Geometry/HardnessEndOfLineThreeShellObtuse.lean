import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalCornerCut
import Mathlib.Tactic

/-!
# The final shell also works for an obtuse tangent/default pair

The upward known-source entrance is antiparallel to the negative-height
default. The final shell blends the *negative* tangent with that default,
so its cross term is nonnegative. Orthogonality was stronger than needed.
This proves the exact weaker estimate for the same already-defined shell
formula; the field itself is unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ThreeShellObtuse

open ThreeShellField

/-- A nonnegative cross term preserves the elementary convex lower bound. -/
theorem nonnegative_cross_convex_bound {D : ℕ} (v w : Fin D → ℚ) (a b : ℚ)
    (hCross : 0 ≤ dot v w) (hV : 1 / 4 ≤ squareNorm v) (hW : 1 / 4 ≤ squareNorm w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hSum : a + b = 1) :
    1 / 16 ≤ squareNorm (blend a v b w) := by
  have hMiddle : 0 ≤ 2 * a * b * dot v w := mul_nonneg (by positivity) hCross
  have hLeft : 0 ≤ a ^ 2 * squareNorm v := mul_nonneg (sq_nonneg _) (squareNorm_nonnegative _)
  have hRight : 0 ≤ b ^ 2 * squareNorm w := mul_nonneg (sq_nonneg _) (squareNorm_nonnegative _)
  rw [squareNorm_blend]
  by_cases hA : 1 / 2 ≤ a
  · have hASquare : (1 : ℚ) / 4 ≤ a ^ 2 := by nlinarith
    have hProduct := mul_le_mul hASquare hV (by norm_num : (0 : ℚ) ≤ 1 / 4) (sq_nonneg a)
    nlinarith
  · have hB : 1 / 2 ≤ b := by linarith
    have hBSquare : (1 : ℚ) / 4 ≤ b ^ 2 := by nlinarith
    have hProduct := mul_le_mul hBSquare hW (by norm_num : (0 : ℚ) ≤ 1 / 4) (sq_nonneg b)
    nlinarith

/-- The actual unchanged three-shell formula is uniformly nonzero when
its tangent is perpendicular to its normal and has nonpositive dot with
the default. This includes both horizontal phases and the upward entrance. -/
theorem profile_squareNorm_lower {D : ℕ} (tangent normal default : Fin D → ℚ)
    (h : ℚ) (hPositive : 0 < h)
    (hTangent : 1 / 4 ≤ squareNorm tangent) (hDefault : 1 / 4 ≤ squareNorm default)
    (hNormalOrthogonal : dot tangent normal = 0) (hDefaultObtuse : dot tangent default ≤ 0) :
    1 / 16 ≤ squareNorm (profile tangent normal default h) := by
  let q := radiusParameter normal h
  let n := normalDirection normal h
  have hQ : 0 ≤ q := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  have hN : squareNorm n = q := normalDirection_squareNorm normal h
  have hTN : dot tangent n = 0 := ThreeShellField.normal_orthogonal tangent normal h hNormalOrthogonal
  have hNT : dot n (scaled (-1) tangent) = 0 := by
    rw [dot_scaled_right, dot_comm n tangent, hTN, mul_zero]
  have hMinus : 1 / 4 ≤ squareNorm (scaled (-1) tangent) := by
    simpa [squareNorm_scaled] using hTangent
  have hCross : 0 ≤ dot (scaled (-1) tangent) default := by
    rw [dot_scaled_left]
    linarith
  unfold profile
  change 1 / 16 ≤ squareNorm (if q ≤ 1 then _ else if q ≤ 4 then _ else if q ≤ 9 then _ else _)
  split_ifs with hOne hFour hNine
  · by_cases hSmall : q ≤ 1 / 2
    · exact orthogonal_large_left tangent n (1 - q) q hTN hTangent (by linarith)
    · apply orthogonal_large_right tangent n (1 - q) q hTN
      · rw [hN]; linarith
      · linarith
  · apply orthogonal_convex_bound n (scaled (-1) tangent) ((4 - q) / 3) ((q - 1) / 3) hNT
    · rw [hN]; linarith
    · exact hMinus
    · ring
  · exact nonnegative_cross_convex_bound (scaled (-1) tangent) default
      ((9 - q) / 5) ((q - 4) / 5) hCross hMinus hDefault (by linarith) (by linarith) (by ring)
  · exact (by norm_num : (1 : ℚ) / 16 ≤ 1 / 4).trans hDefault

/-- At an actual shortcut corner, nonpositive incoming/default and
outgoing/default dots suffice whenever the offsets delimit its true wedge. -/
theorem corner_profile_squareNorm_lower {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ)
    (hPositive : 0 < h) (hIncoming : 0 < squareNorm incoming) (hOutgoing : 0 < squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset vertex incoming x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset vertex outgoing x H)
    (hDen : 0 < RationalCornerCut.incomingOffset vertex incoming x H + RationalCornerCut.outgoingOffset vertex outgoing x H)
    (hSpeed : squareNorm incoming + squareNorm outgoing ≤ speed) (hQuarter : 1 / 4 ≤ speed)
    (hDefault : 1 / 4 ≤ squareNorm default)
    (hInDefault : dot incoming default ≤ 0) (hOutDefault : dot outgoing default ≤ 0) :
    1 / 16 ≤ squareNorm (profile (RationalCornerCut.velocity vertex incoming outgoing x H speed)
      (RationalCornerCut.normal vertex incoming outgoing x H) default h) := by
  have hA := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hIn hOut hDen
  apply profile_squareNorm_lower _ _ _ h hPositive
  · exact RationalCornerCut.velocity_squareNorm_lower vertex incoming outgoing x H speed
      hIncoming hOutgoing hOrthogonal hSpeed hQuarter
  · exact hDefault
  · exact RationalCornerCut.normal_orthogonal vertex incoming outgoing x H speed
      hIncoming hOutgoing hOrthogonal (ne_of_gt hDen)
  · rw [RationalCornerCut.velocity, RationalCornerCut.dot_blend_left]
    have hFirst : 0 ≤ speed * RationalCornerCut.alpha vertex incoming outgoing x H / squareNorm incoming :=
      div_nonneg (mul_nonneg (by linarith) hA.1) hIncoming.le
    have hSecond : 0 ≤ speed * (1 - RationalCornerCut.alpha vertex incoming outgoing x H) / squareNorm outgoing :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [hA.2])) hOutgoing.le
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hFirst hInDefault)
      (mul_nonpos_of_nonneg_of_nonpos hSecond hOutDefault)

end ThreeShellObtuse
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
