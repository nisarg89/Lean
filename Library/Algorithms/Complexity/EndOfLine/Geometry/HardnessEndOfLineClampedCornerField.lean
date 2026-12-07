import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldParameters
import Mathlib.Tactic

/-!
# A bounded-denominator extension equal to the literal corner everywhere

Replace the actual corner denominator d by max(H/2,d) in an auxiliary
formula. If d≥H/2 the formulas are identical. If d<H/2, the normal-error
identity holds for every proposed mixture parameter, so Cauchy-Schwarz
forces both profiles outside their last shell. Both are then exactly the
default. The literal guarded field therefore equals this denominator-
clamped profile on every query, not merely on the active wedge. This
removes the last near-zero division issue from whole-cube Lipschitz bounds.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ClampedCornerField

open ThreeShellField

/-- The corner point and velocity with an explicit scalar parameter. -/
def pointAt {D : ℕ} (vertex incoming outgoing : Fin D → ℚ) (H a : ℚ) : Fin D → ℚ :=
  fun i => vertex i - H * a * incoming i + H * (1 - a) * outgoing i

def normalAt {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H a : ℚ) : Fin D → ℚ :=
  OrthogonalProjection.difference x (pointAt vertex incoming outgoing H a)

def velocityAt {D : ℕ} (incoming outgoing : Fin D → ℚ) (a speed : ℚ) : Fin D → ℚ :=
  blend (speed * a / squareNorm incoming) incoming (speed * (1 - a) / squareNorm outgoing) outgoing

def denominator {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : ℚ :=
  RationalCornerCut.incomingOffset vertex incoming x H + RationalCornerCut.outgoingOffset vertex outgoing x H

def clampedDenominator {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : ℚ :=
  max (H / 2) (denominator vertex incoming outgoing x H)

def alpha {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : ℚ :=
  RationalCornerCut.outgoingOffset vertex outgoing x H / clampedDenominator vertex incoming outgoing x H

/-- The bounded-denominator auxiliary profile has an explicit rational
formula and agrees with the unchanged implementation below. -/
def profile {D : ℕ} (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ) : Fin D → ℚ :=
  ThreeShellField.profile (velocityAt incoming outgoing (alpha vertex incoming outgoing x H) speed)
    (normalAt vertex incoming outgoing x H (alpha vertex incoming outgoing x H)) default h

/-- Expansion valid for an arbitrary scalar a, not only the corner's
computed balance ratio. -/
theorem dot_normalAt {D : ℕ} (vertex incoming outgoing x v : Fin D → ℚ) (H a : ℚ) :
    dot v (normalAt vertex incoming outgoing x H a) =
      -dot v (OrthogonalProjection.difference vertex x) - H * a * dot v incoming + H * (1 - a) * dot v outgoing := by
  unfold dot normalAt pointAt OrthogonalProjection.difference
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The decisive denominator-error identity is independent of a. This
is why clamping division cannot create a different active profile. -/
theorem denominator_error_identity {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H a : ℚ)
    (hIncoming : squareNorm incoming ≠ 0) (hOutgoing : squareNorm outgoing ≠ 0)
    (hOrthogonal : dot incoming outgoing = 0) :
    denominator vertex incoming outgoing x H =
      H - dot incoming (normalAt vertex incoming outgoing x H a) / squareNorm incoming +
        dot outgoing (normalAt vertex incoming outgoing x H a) / squareNorm outgoing := by
  rw [dot_normalAt, dot_normalAt, OrthogonalProjection.dot_self, OrthogonalProjection.dot_self,
    dot_comm outgoing incoming, hOrthogonal]
  unfold denominator RationalCornerCut.incomingOffset RationalCornerCut.outgoingOffset RationalCornerCut.relativeParameter
  field_simp [hIncoming, hOutgoing]
  ring

/-- Any proposed corner point within 3h of the query forces the original
unclamped denominator to be at least H/2. -/
theorem denominator_half_lower_of_normalAt {D : ℕ}
    (vertex incoming outgoing x : Fin D → ℚ) (H h a : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hNormal : squareNorm (normalAt vertex incoming outgoing x H a) ≤ 9 * h ^ 2) :
    H / 2 ≤ denominator vertex incoming outgoing x H := by
  have hIncomingPositive : 0 < squareNorm incoming := by linarith
  have hOutgoingPositive : 0 < squareNorm outgoing := by linarith
  have hInError := RationalCornerGuard.relative_error_bound incoming (normalAt vertex incoming outgoing x H a)
    h hPositive.le hIncoming hNormal
  have hOutError := RationalCornerGuard.relative_error_bound outgoing (normalAt vertex incoming outgoing x H a)
    h hPositive.le hOutgoing hNormal
  rw [abs_le] at hInError hOutError
  rw [denominator_error_identity vertex incoming outgoing x H a (ne_of_gt hIncomingPositive)
    (ne_of_gt hOutgoingPositive) hOrthogonal]
  linarith

/-- The clamped denominator has the exact uniform positive margin used
in the global rational quotient bounds. -/
theorem clampedDenominator_half_lower {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) :
    H / 2 ≤ clampedDenominator vertex incoming outgoing x H := le_max_left _ _

theorem clampedDenominator_positive {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) (hH : 0 < H) :
    0 < clampedDenominator vertex incoming outgoing x H := by
  have h := clampedDenominator_half_lower vertex incoming outgoing x H
  linarith

/-- In the only region where the denominator was changed, the clamped
profile has already reached the default shell. -/
theorem profile_default_of_denominator_lt {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0) (hDen : denominator vertex incoming outgoing x H < H / 2) :
    profile vertex incoming outgoing x default H h speed = default := by
  apply EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive
  by_contra hNot
  have hLower := denominator_half_lower_of_normalAt vertex incoming outgoing x H h
    (alpha vertex incoming outgoing x H) hPositive hGap hIncoming hOutgoing hOrthogonal (lt_of_not_ge hNot).le
  linarith

/-- The original guarded routine is the same default in that region. -/
theorem original_default_of_denominator_lt {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0) (hDen : denominator vertex incoming outgoing x H < H / 2) :
    RationalCornerGuard.field vertex incoming outgoing x default H h speed = default := by
  rw [RationalCornerGuard.field_eq_profile vertex incoming outgoing x default H h speed
    hPositive hGap hIncoming hOutgoing hOrthogonal]
  apply EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive
  by_contra hNot
  have hNormal : squareNorm (normalAt vertex incoming outgoing x H (RationalCornerCut.alpha vertex incoming outgoing x H)) ≤ 9 * h ^ 2 :=
    (lt_of_not_ge hNot).le
  have hLower := denominator_half_lower_of_normalAt vertex incoming outgoing x H h
    (RationalCornerCut.alpha vertex incoming outgoing x H) hPositive hGap hIncoming hOutgoing hOrthogonal hNormal
  linarith

/-- Exact all-query equality with the unchanged literal guarded corner.
This is the bridge used for global whole-cube rational Lipschitz estimates. -/
theorem field_eq_clamped_profile {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0) :
    RationalCornerGuard.field vertex incoming outgoing x default H h speed =
      profile vertex incoming outgoing x default H h speed := by
  by_cases hDen : H / 2 ≤ denominator vertex incoming outgoing x H
  · have hGuard : 0 < denominator vertex incoming outgoing x H := by linarith
    have hAlpha : alpha vertex incoming outgoing x H = RationalCornerCut.alpha vertex incoming outgoing x H := by
      unfold alpha clampedDenominator
      rw [max_eq_right hDen]
      rfl
    unfold RationalCornerGuard.field
    rw [if_pos (show 0 < RationalCornerCut.incomingOffset vertex incoming x H +
      RationalCornerCut.outgoingOffset vertex outgoing x H from hGuard)]
    unfold profile
    rw [hAlpha]
    rfl
  · have hDenLt := lt_of_not_ge hDen
    rw [original_default_of_denominator_lt vertex incoming outgoing x default H h speed hPositive hGap
      hIncoming hOutgoing hOrthogonal hDenLt,
      profile_default_of_denominator_lt vertex incoming outgoing x default H h speed hPositive hGap
        hIncoming hOutgoing hOrthogonal hDenLt]

end ClampedCornerField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
