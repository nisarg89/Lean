import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLinePhaseCornerField
import Mathlib.Tactic

/-!
# Exact straight/corner field handoffs on the two cut hyperplanes

The incoming corner parameter is the ordinary segment parameter minus one;
the outgoing one is the ordinary segment parameter. On the two cut
hyperplanes the actual projection normals and speed-normalized velocities
therefore agree. The full rational shell profiles, not just their centers,
match exactly. These identities are used when assembling the global field.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace CornerInterfaces

open ThreeShellField

/-- Rebase an ordinary line parameter from its start to its finish. -/
theorem relativeParameter_at_finish {D : ℕ} (start finish x : Fin D → ℚ)
    (hne : start ≠ finish) :
    RationalCornerCut.relativeParameter finish (OrthogonalProjection.difference start finish) x =
      OrthogonalProjection.lineParameter start finish x - 1 := by
  let v := OrthogonalProjection.difference start finish
  have hA : squareNorm v ≠ 0 := ne_of_gt (OrthogonalProjection.squareNorm_difference_pos start finish hne)
  have hDot : dot v (OrthogonalProjection.difference finish x) =
      dot v (OrthogonalProjection.difference start x) - squareNorm v := by
    unfold dot squareNorm
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v, OrthogonalProjection.difference]
    ring
  change dot v (OrthogonalProjection.difference finish x) / squareNorm v =
    dot v (OrthogonalProjection.difference start x) / squareNorm v - 1
  rw [hDot, sub_div, div_self hA]

/-- Rebasing at the start changes no parameter. -/
theorem relativeParameter_at_start {D : ℕ} (start finish x : Fin D → ℚ) :
    RationalCornerCut.relativeParameter start (OrthogonalProjection.difference start finish) x =
      OrthogonalProjection.lineParameter start finish x := rfl

/-- The incoming cut point is precisely the ordinary orthogonal
projection on the incoming cut hyperplane. -/
theorem incoming_projection_eq_cut {D : ℕ} (start finish outgoing x : Fin D → ℚ)
    (H : ℚ) (hne : start ≠ finish)
    (hIn : RationalCornerCut.incomingOffset finish (OrthogonalProjection.difference start finish) x H = 0)
    (hOut : RationalCornerCut.outgoingOffset finish outgoing x H ≠ 0) :
    RationalCornerCut.cutPoint finish (OrthogonalProjection.difference start finish) outgoing x H =
      OrthogonalProjection.projection start finish x := by
  have hParameter : OrthogonalProjection.lineParameter start finish x = 1 - H := by
    have hRelative := relativeParameter_at_finish start finish x hne
    unfold RationalCornerCut.incomingOffset at hIn
    linarith
  rw [(RationalCornerCut.incoming_interface finish
    (OrthogonalProjection.difference start finish) outgoing x H 1 hIn hOut).1]
  funext i
  rw [OrthogonalProjection.projection, hParameter]
  dsimp [OrthogonalProjection.point, OrthogonalProjection.difference]
  ring

/-- The outgoing cut point is likewise its ordinary orthogonal projection. -/
theorem outgoing_projection_eq_cut {D : ℕ} (start finish incoming x : Fin D → ℚ)
    (H : ℚ)
    (hOut : RationalCornerCut.outgoingOffset start (OrthogonalProjection.difference start finish) x H = 0)
    (hIn : RationalCornerCut.incomingOffset start incoming x H ≠ 0) :
    RationalCornerCut.cutPoint start incoming (OrthogonalProjection.difference start finish) x H =
      OrthogonalProjection.projection start finish x := by
  have hParameter : OrthogonalProjection.lineParameter start finish x = H := by
    have hRelative := relativeParameter_at_start start finish x
    unfold RationalCornerCut.outgoingOffset at hOut
    linarith
  rw [(RationalCornerCut.outgoing_interface start incoming
    (OrthogonalProjection.difference start finish) x H 1 hOut hIn).1]
  funext i
  rw [OrthogonalProjection.projection, hParameter]
  rfl

/-- At an incoming interface, the complete actual guarded corner field
is the same rational vector as the adjoining speed-normalized straight
phase field. No external field-agreement premise remains. -/
theorem incoming_field_eq_straight {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne : u ≠ v) (phase phase' : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hIn : RationalCornerCut.incomingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u v phase) x H = 0)
    (hOut : 0 < RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u' v' phase') x H) :
    PhaseCornerField.field (SegmentField.finish u v phase) u v u' v' phase phase' x H h =
      PhaseCornerField.straightField u v phase x h := by
  let vertex := SegmentField.finish u v phase
  let incoming := SegmentField.tangent u v phase
  let outgoing := SegmentField.tangent u' v' phase'
  have hGuard : 0 < RationalCornerCut.incomingOffset vertex incoming x H +
      RationalCornerCut.outgoingOffset vertex outgoing x H := by
    change 0 < RationalCornerCut.incomingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent u v phase) x H + _
    rw [hIn]
    simpa using hOut
  have hVelocity := (RationalCornerCut.incoming_interface vertex incoming outgoing x
    H (PhaseCornerField.speed N) hIn (ne_of_gt hOut)).2
  have hProjection := incoming_projection_eq_cut (SegmentField.start u v phase)
    (SegmentField.finish u v phase) outgoing x H (SegmentField.start_ne_finish u v hne phase)
    hIn (ne_of_gt hOut)
  unfold PhaseCornerField.field RationalCornerGuard.field
  rw [if_pos hGuard, hVelocity]
  change ThreeShellField.profile (PhaseCornerField.straightVelocity u v phase)
      (RationalCornerCut.normal vertex incoming outgoing x H) (SegmentField.defaultVector N) h = _
  have hNormal : RationalCornerCut.normal vertex incoming outgoing x H =
      OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x := by
    change OrthogonalProjection.difference x
      (RationalCornerCut.cutPoint (SegmentField.finish u v phase)
        (OrthogonalProjection.difference (SegmentField.start u v phase)
          (SegmentField.finish u v phase)) outgoing x H) =
      OrthogonalProjection.difference x
        (OrthogonalProjection.projection (SegmentField.start u v phase)
          (SegmentField.finish u v phase) x)
    exact congrArg (OrthogonalProjection.difference x) hProjection
  rw [hNormal]
  rfl

/-- At an outgoing interface, the same equality holds with the outgoing
phase's straight routine. -/
theorem outgoing_field_eq_straight {N : ℕ} (u v u' v' : Fin N → Bool)
    (phase phase' : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hOut : RationalCornerCut.outgoingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u' v' phase') x H = 0)
    (hIn : 0 < RationalCornerCut.incomingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u v phase) x H) :
    PhaseCornerField.field (SegmentField.start u' v' phase') u v u' v' phase phase' x H h =
      PhaseCornerField.straightField u' v' phase' x h := by
  let vertex := SegmentField.start u' v' phase'
  let incoming := SegmentField.tangent u v phase
  let outgoing := SegmentField.tangent u' v' phase'
  have hGuard : 0 < RationalCornerCut.incomingOffset vertex incoming x H +
      RationalCornerCut.outgoingOffset vertex outgoing x H := by
    change 0 < _ + RationalCornerCut.outgoingOffset (SegmentField.start u' v' phase')
      (SegmentField.tangent u' v' phase') x H
    rw [hOut]
    simpa using hIn
  have hVelocity := (RationalCornerCut.outgoing_interface vertex incoming outgoing x
    H (PhaseCornerField.speed N) hOut (ne_of_gt hIn)).2
  have hProjection := outgoing_projection_eq_cut (SegmentField.start u' v' phase')
    (SegmentField.finish u' v' phase') incoming x H hOut (ne_of_gt hIn)
  unfold PhaseCornerField.field RationalCornerGuard.field
  rw [if_pos hGuard, hVelocity]
  change ThreeShellField.profile (PhaseCornerField.straightVelocity u' v' phase')
      (RationalCornerCut.normal vertex incoming outgoing x H) (SegmentField.defaultVector N) h = _
  have hNormal : RationalCornerCut.normal vertex incoming outgoing x H =
      OrthogonalProjection.normal (SegmentField.start u' v' phase') (SegmentField.finish u' v' phase') x := by
    change OrthogonalProjection.difference x
      (RationalCornerCut.cutPoint (SegmentField.start u' v' phase') incoming
        (OrthogonalProjection.difference (SegmentField.start u' v' phase')
          (SegmentField.finish u' v' phase')) x H) =
      OrthogonalProjection.difference x
        (OrthogonalProjection.projection (SegmentField.start u' v' phase')
          (SegmentField.finish u' v' phase') x)
    exact congrArg (OrthogonalProjection.difference x) hProjection
  rw [hNormal]
  rfl

end CornerInterfaces
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
