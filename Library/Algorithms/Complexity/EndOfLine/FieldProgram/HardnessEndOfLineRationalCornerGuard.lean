import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalCornerCut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Discharging the corner denominator guard from actual tube geometry

Mathlib's finite Cauchy-Schwarz inequality bounds both normalized projection
errors by 6h in the active three-shell region. Their difference expresses
the corner denominator exactly, so a cut length H≥24h forces denominator
positivity there. Outside that region the shell formula already equals the
default. Thus a literal rational positivity guard totalizes the corner
routine without adding a geometric or machine premise.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalCornerGuard

open ThreeShellField RationalCornerCut

/-- Direct reuse of Mathlib's finite squared Cauchy-Schwarz inequality. -/
theorem dot_square_le {D : ℕ} (v n : Fin D → ℚ) :
    (dot v n) ^ 2 ≤ squareNorm v * squareNorm n :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v n

/-- A quarter-square-length route direction and a 3h-near normal give a
normalized parameter error at most 6h, with no square-root operation. -/
theorem relative_error_bound {D : ℕ} (v n : Fin D → ℚ) (h : ℚ)
    (hNonnegative : 0 ≤ h) (hV : 1 / 4 ≤ squareNorm v)
    (hN : squareNorm n ≤ 9 * h ^ 2) : |dot v n / squareNorm v| ≤ 6 * h := by
  let A := squareNorm v
  let e := dot v n / A
  have hA : 0 < A := by dsimp [A]; linarith
  have hCauchy := dot_square_le v n
  have hProduct : e * A = dot v n := div_mul_cancel₀ _ (ne_of_gt hA)
  have hSquare : e ^ 2 * A ^ 2 = (dot v n) ^ 2 := by
    have h := congrArg (fun q : ℚ => q ^ 2) hProduct
    nlinarith
  have hScaled : e ^ 2 * A ≤ squareNorm n := by
    by_contra hNot
    have hPositive : 0 < A * (e ^ 2 * A - squareNorm n) :=
      mul_pos hA (sub_pos.mpr (lt_of_not_ge hNot))
    dsimp [A] at hSquare hPositive
    nlinarith
  have hQuarter : e ^ 2 * (1 / 4) ≤ e ^ 2 * A :=
    mul_le_mul_of_nonneg_left hV (sq_nonneg e)
  have hE : e ^ 2 ≤ 36 * h ^ 2 := by nlinarith
  change |e| ≤ 6 * h
  have hAbs := abs_nonneg e
  have hAbsSquare := sq_abs e
  nlinarith

/-- The denominator is H minus the incoming normalized normal error plus
the outgoing normalized normal error. The equality holds even when the
original denominator is zero, so it may be used to prove that it is not. -/
theorem denominator_error_identity {D : ℕ}
    (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ)
    (hIncoming : squareNorm incoming ≠ 0) (hOutgoing : squareNorm outgoing ≠ 0)
    (hOrthogonal : dot incoming outgoing = 0) :
    incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H =
      H - dot incoming (RationalCornerCut.normal vertex incoming outgoing x H) / squareNorm incoming +
        dot outgoing (RationalCornerCut.normal vertex incoming outgoing x H) / squareNorm outgoing := by
  rw [RationalCornerCut.dot_normal, RationalCornerCut.dot_normal,
    OrthogonalProjection.dot_self, OrthogonalProjection.dot_self,
    dot_comm outgoing incoming, hOrthogonal]
  unfold incomingOffset outgoingOffset relativeParameter
  field_simp [hIncoming, hOutgoing]
  ring

/-- In the active shell tube, the computed corner denominator has an
explicit lower bound H−12h. -/
theorem denominator_lower_in_tube {D : ℕ}
    (vertex incoming outgoing x : Fin D → ℚ) (H h : ℚ) (hNonnegative : 0 ≤ h)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hNormal : squareNorm (RationalCornerCut.normal vertex incoming outgoing x H) ≤ 9 * h ^ 2) :
    H - 12 * h ≤ incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H := by
  have hInPositive : 0 < squareNorm incoming := by linarith
  have hOutPositive : 0 < squareNorm outgoing := by linarith
  have hInError := relative_error_bound incoming (RationalCornerCut.normal vertex incoming outgoing x H)
    h hNonnegative hIncoming hNormal
  have hOutError := relative_error_bound outgoing (RationalCornerCut.normal vertex incoming outgoing x H)
    h hNonnegative hOutgoing hNormal
  rw [denominator_error_identity vertex incoming outgoing x H
    (ne_of_gt hInPositive) (ne_of_gt hOutPositive) hOrthogonal]
  rw [abs_le] at hInError hOutError
  linarith

/-- A fixed polynomially separated choice of shell and cut widths makes
the corner denominator positive wherever the corner profile is active. -/
theorem denominator_positive_in_tube {D : ℕ}
    (vertex incoming outgoing x : Fin D → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hNormal : squareNorm (RationalCornerCut.normal vertex incoming outgoing x H) ≤ 9 * h ^ 2) :
    0 < incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H := by
  have hLower := denominator_lower_in_tube vertex incoming outgoing x H h hPositive.le
    hIncoming hOutgoing hOrthogonal hNormal
  linarith

/-- Literal guarded corner routine. A failed guard returns the same fixed
default that the three-shell formula already has outside its active tube. -/
def field {D : ℕ} (vertex incoming outgoing x default : Fin D → ℚ)
    (H h speed : ℚ) : Fin D → ℚ :=
  if 0 < incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H then
    ThreeShellField.profile (velocity vertex incoming outgoing x H speed)
      (RationalCornerCut.normal vertex incoming outgoing x H) default h
  else default

/-- The guard does not change the intended formula at any point, because
its only possible failures are in the already-default outer region. -/
theorem field_eq_profile {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0) :
    field vertex incoming outgoing x default H h speed =
      ThreeShellField.profile (velocity vertex incoming outgoing x H speed)
        (RationalCornerCut.normal vertex incoming outgoing x H) default h := by
  unfold field
  split_ifs with hGuard
  · rfl
  · have hOutside : 9 * h ^ 2 < squareNorm (RationalCornerCut.normal vertex incoming outgoing x H) := by
      by_contra hNot
      exact hGuard (denominator_positive_in_tube vertex incoming outgoing x H h hPositive hGap
        hIncoming hOutgoing hOrthogonal (le_of_not_gt hNot))
    have hH2 : 0 < h ^ 2 := sq_pos_of_pos hPositive
    have hQ : 9 < radiusParameter (RationalCornerCut.normal vertex incoming outgoing x H) h :=
      (lt_div_iff₀ hH2).mpr (by nlinarith)
    simp [ThreeShellField.profile, show ¬ radiusParameter (RationalCornerCut.normal vertex incoming outgoing x H) h ≤ 1 by linarith,
      show ¬ radiusParameter (RationalCornerCut.normal vertex incoming outgoing x H) h ≤ 4 by linarith,
      show ¬ radiusParameter (RationalCornerCut.normal vertex incoming outgoing x H) h ≤ 9 by linarith]

/-- The total guarded field has a uniform displacement bound. Its guard
is proved from the constructed local geometry, rather than supplied as an
additional premise to the final source reduction. -/
theorem field_squareNorm_lower {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hSpeed : squareNorm incoming + squareNorm outgoing ≤ speed) (hQuarter : 1 / 4 ≤ speed)
    (hDefault : 1 / 4 ≤ squareNorm default)
    (hInDefault : dot incoming default = 0) (hOutDefault : dot outgoing default = 0) :
    1 / 16 ≤ squareNorm (field vertex incoming outgoing x default H h speed) := by
  unfold field
  split_ifs with hGuard
  · apply corner_profile_squareNorm_lower vertex incoming outgoing x default H h speed hPositive
      (by linarith) (by linarith) hOrthogonal (ne_of_gt hGuard)
      hSpeed hQuarter hDefault hInDefault hOutDefault
  · exact (by norm_num : (1 : ℚ) / 16 ≤ 1 / 4).trans hDefault

end RationalCornerGuard
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
