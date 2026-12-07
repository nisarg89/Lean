import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineEndpointCaps
import Mathlib.Tactic

/-!
# Unconditional cut-plane agreement for the actual guarded corner routine

The earlier algebraic handoff identities required the other wedge offset
to be positive. Here that condition is discharged. If it fails, Cauchy-
Schwarz forces the straight normal outside the last shell, where both
routines are exactly the default. Thus the entire cut hyperplanes glue,
including points far from the intended path and points at a failed guard.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace CornerInterfaceGuards

open ThreeShellField

/-- A direction orthogonal to a line sees only its normal displacement,
independently of the longitudinal projection parameter. -/
theorem transverse_dot_normal {D : ℕ} (start finish x transverse : Fin D → ℚ)
    (hOrthogonal : dot transverse (OrthogonalProjection.difference start finish) = 0) :
    dot transverse (OrthogonalProjection.normal start finish x) =
      -dot transverse (OrthogonalProjection.difference start x) := by
  have hVector : OrthogonalProjection.normal start finish x =
      blend (-1) (OrthogonalProjection.difference start x)
        (OrthogonalProjection.lineParameter start finish x) (OrthogonalProjection.difference start finish) := by
    funext i
    dsimp [OrthogonalProjection.normal, OrthogonalProjection.projection,
      OrthogonalProjection.point, OrthogonalProjection.difference, blend]
    ring
  rw [hVector, dot_comm, RationalCornerCut.dot_blend_left]
  rw [dot_comm (OrthogonalProjection.difference start x) transverse,
    dot_comm (OrthogonalProjection.difference start finish) transverse, hOrthogonal]
  ring

/-- The relative incoming parameter at the finish has the same transverse
normal identity, because shifting by the incoming line direction is absent
from the perpendicular direction being measured. -/
theorem transverse_dot_normal_at_finish {D : ℕ} (start finish x transverse : Fin D → ℚ)
    (hOrthogonal : dot transverse (OrthogonalProjection.difference start finish) = 0) :
    dot transverse (OrthogonalProjection.normal start finish x) =
      -dot transverse (OrthogonalProjection.difference finish x) := by
  have hDot : dot transverse (OrthogonalProjection.difference finish x) =
      dot transverse (OrthogonalProjection.difference start x) := by
    rw [OrthogonalProjection.dot_difference_right, OrthogonalProjection.dot_difference_right]
    have hEq : dot transverse finish - dot transverse start = 0 := by
      simpa only [OrthogonalProjection.dot_difference_right] using hOrthogonal
    linarith
  rw [transverse_dot_normal start finish x transverse hOrthogonal, hDot]

/-- Failed incoming offset at the outgoing cut plane forces the actual
straight field into its already-constant outer shell. -/
theorem outgoing_bad_offset_is_far {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne : u ≠ v) (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hBad : RationalCornerCut.incomingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u v phase) x H ≤ 0) :
    9 * h ^ 2 < squareNorm (OrthogonalProjection.normal
      (SegmentField.start u' v' phase') (SegmentField.finish u' v' phase') x) := by
  by_contra hNot
  have hNormal := RationalCornerGuard.relative_error_bound (SegmentField.tangent u v phase)
    (OrthogonalProjection.normal (SegmentField.start u' v' phase') (SegmentField.finish u' v' phase') x)
    h hPositive.le (SegmentField.tangent_squareNorm_lower u v hne phase) (le_of_not_gt hNot)
  have hDot := transverse_dot_normal (SegmentField.start u' v' phase')
    (SegmentField.finish u' v' phase') x (SegmentField.tangent u v phase)
    (PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks)
  rw [hDot, neg_div, abs_neg] at hNormal
  change |RationalCornerCut.relativeParameter (SegmentField.start u' v' phase')
    (SegmentField.tangent u v phase) x| ≤ 6 * h at hNormal
  rw [abs_le] at hNormal
  unfold RationalCornerCut.incomingOffset at hBad
  linarith

/-- Failed outgoing offset at the incoming cut plane is likewise outside
all nonconstant straight shells. -/
theorem incoming_bad_offset_is_far {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hBad : RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u' v' phase') x H ≤ 0) :
    9 * h ^ 2 < squareNorm (OrthogonalProjection.normal
      (SegmentField.start u v phase) (SegmentField.finish u v phase) x) := by
  by_contra hNot
  have hNormal := RationalCornerGuard.relative_error_bound (SegmentField.tangent u' v' phase')
    (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x)
    h hPositive.le (SegmentField.tangent_squareNorm_lower u' v' hne' phase') (le_of_not_gt hNot)
  have hOrthogonal : dot (SegmentField.tangent u' v' phase') (SegmentField.tangent u v phase) = 0 := by
    rw [dot_comm]
    exact PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks
  have hDot := transverse_dot_normal_at_finish (SegmentField.start u v phase)
    (SegmentField.finish u v phase) x (SegmentField.tangent u' v' phase') hOrthogonal
  rw [hDot, neg_div, abs_neg] at hNormal
  change |RationalCornerCut.relativeParameter (SegmentField.finish u v phase)
    (SegmentField.tangent u' v' phase') x| ≤ 6 * h at hNormal
  rw [abs_le] at hNormal
  unfold RationalCornerCut.outgoingOffset at hBad
  linarith

/-- The full outgoing cut plane glues, with no residual positivity or
near-path premise supplied by a caller. -/
theorem outgoing_field_eq_straight {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne : u ≠ v) (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hOut : RationalCornerCut.outgoingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u' v' phase') x H = 0) :
    PhaseCornerField.field (SegmentField.start u' v' phase') u v u' v' phase phase' x H h =
      PhaseCornerField.straightField u' v' phase' x h := by
  by_cases hIn : 0 < RationalCornerCut.incomingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u v phase) x H
  · exact CornerInterfaces.outgoing_field_eq_straight u v u' v' phase phase' x H h hOut hIn
  · have hBad := le_of_not_gt hIn
    have hFar := outgoing_bad_offset_is_far u v u' v' hne phase phase' hBlocks x H h hPositive hGap hBad
    have hStraight : PhaseCornerField.straightField u' v' phase' x h = SegmentField.defaultVector N :=
      EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive hFar.le
    rw [hStraight]
    unfold PhaseCornerField.field RationalCornerGuard.field
    rw [hOut, add_zero]
    exact if_neg hIn

/-- The complete incoming cut plane also glues, including its failed-
guard and outer-shell portions. -/
theorem incoming_field_eq_straight {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hIn : RationalCornerCut.incomingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u v phase) x H = 0) :
    PhaseCornerField.field (SegmentField.finish u v phase) u v u' v' phase phase' x H h =
      PhaseCornerField.straightField u v phase x h := by
  by_cases hOut : 0 < RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u' v' phase') x H
  · exact CornerInterfaces.incoming_field_eq_straight u v u' v' hne phase phase' x H h hIn hOut
  · have hBad := le_of_not_gt hOut
    have hFar := incoming_bad_offset_is_far u v u' v' hne' phase phase' hBlocks x H h hPositive hGap hBad
    have hStraight : PhaseCornerField.straightField u v phase x h = SegmentField.defaultVector N :=
      EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive hFar.le
    rw [hStraight]
    unfold PhaseCornerField.field RationalCornerGuard.field
    rw [hIn, zero_add]
    exact if_neg hOut

end CornerInterfaceGuards
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
