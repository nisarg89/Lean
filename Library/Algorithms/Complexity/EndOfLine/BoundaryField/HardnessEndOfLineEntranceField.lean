import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineNeighborFieldGluing
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellObtuse
import Mathlib.Tactic

/-!
# The actual upward entrance and its bend into the source edge

The vertical entrance has the same global rational speed as all graph
phases. Its default dot is negative rather than zero; the obtuse variant
of the unchanged three-shell estimate handles this exactly. The source
bend uses the actual vertical tangent and outgoing first-phase tangent.
Its guarded denominator and every displacement premise are discharged
from those concrete vectors on the actual corner wedge.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace EntranceField

open ThreeShellField

/-- The literal lower boundary and source-node endpoints of the entrance. -/
def start {N : ℕ} (source : Fin N → Bool) : Fin (3 * N + 1) → ℚ :=
  SegmentField.flatten (SourceCollar.entrance source 0)

def finish {N : ℕ} (source : Fin N → Bool) : Fin (3 * N + 1) → ℚ :=
  PhaseAdjacency.vertex source

/-- Height changes by 3/4, and all three binary blocks are constant. -/
def tangent (N : ℕ) : Fin (3 * N + 1) → ℚ := Fin.cases (3 / 4) (fun _ => 0)

theorem difference_eq_tangent {N : ℕ} (source : Fin N → Bool) :
    OrthogonalProjection.difference (start source) (finish source) = tangent N := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [OrthogonalProjection.difference, start, finish, PhaseAdjacency.vertex,
      SegmentField.flatten, tangent, SourceCollar.entrance]
  · simp [OrthogonalProjection.difference, start, finish, PhaseAdjacency.vertex,
      SegmentField.flatten, tangent, SourceCollar.entrance]

@[simp] theorem tangent_squareNorm (N : ℕ) : squareNorm (tangent N) = 9 / 16 := by
  norm_num [squareNorm, tangent, Fin.sum_univ_succ]

theorem start_ne_finish {N : ℕ} (source : Fin N → Bool) : start source ≠ finish source := by
  intro h
  have hi := congrFun h 0
  norm_num [start, finish, PhaseAdjacency.vertex, SegmentField.flatten, SourceCollar.entrance] at hi

/-- The entrance's global-speed normalization agrees with the incoming
corner interface, just as for every horizontal graph phase. -/
def velocity (N : ℕ) : Fin (3 * N + 1) → ℚ :=
  scaled (PhaseCornerField.speed N / squareNorm (tangent N)) (tangent N)

@[simp] theorem velocity_height (N : ℕ) : velocity N 0 = (4 / 3) * PhaseCornerField.speed N := by
  simp [velocity, scaled, tangent]
  ring

theorem velocity_squareNorm_lower (N : ℕ) : 1 / 4 ≤ squareNorm (velocity N) := by
  have hSpeed : (1 : ℚ) ≤ PhaseCornerField.speed N := by
    unfold PhaseCornerField.speed
    exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)
  rw [velocity, squareNorm_scaled, tangent_squareNorm]
  nlinarith

/-- The upward tangent and negative-height default are an obtuse pair. -/
theorem tangent_default_dot (N : ℕ) : dot (tangent N) (SegmentField.defaultVector N) = -3 / 8 := by
  norm_num [dot, tangent, SegmentField.defaultVector, Fin.sum_univ_succ]

theorem velocity_default_nonpositive (N : ℕ) : dot (velocity N) (SegmentField.defaultVector N) ≤ 0 := by
  rw [velocity, dot_scaled_left, tangent_default_dot, tangent_squareNorm]
  have hSpeed := PhaseCornerField.speed_positive N
  nlinarith

/-- The actual straight entrance, before the lower boundary patch. -/
def field {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  profile (velocity N) (OrthogonalProjection.normal (start source) (finish source) x)
    (SegmentField.defaultVector N) h

theorem field_squareNorm_lower {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h) :
    1 / 16 ≤ squareNorm (field source x h) := by
  apply ThreeShellObtuse.profile_squareNorm_lower _ _ _ h hPositive
  · exact velocity_squareNorm_lower N
  · rw [SegmentField.default_squareNorm]
  · rw [velocity, dot_scaled_left]
    have hOrthogonal := OrthogonalProjection.normal_orthogonal (start source) (finish source) x (start_ne_finish source)
    rw [difference_eq_tangent] at hOrthogonal
    rw [hOrthogonal, mul_zero]
  · exact velocity_default_nonpositive N

/-- Vertical and horizontal outgoing directions are exactly orthogonal. -/
theorem tangent_graph_orthogonal {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    dot (tangent N) (SegmentField.tangent u v phase) = 0 := by
  rw [SegmentField.tangent_eq_flatten]
  simp [dot, tangent, SegmentField.flatten, SourceCollar.raisedTangent, Fin.sum_univ_succ]

/-- The same uniform speed covers the vertical squared length and any
outgoing first-phase squared length, including the smallest dimension. -/
theorem speed_covers_pair {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    squareNorm (tangent N) + squareNorm (SegmentField.tangent u v phase) ≤ PhaseCornerField.speed N := by
  have hGraph := PhaseCornerField.tangent_squareNorm_upper u v phase
  have hSpeed : (1 : ℚ) ≤ PhaseCornerField.speed N := by
    unfold PhaseCornerField.speed
    exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)
  rw [tangent_squareNorm]
  linarith

/-- The actual rational shortcut at the distinguished source. -/
def corner {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  RationalCornerGuard.field (finish source) (tangent N) (SegmentField.tangent source target .first)
    x (SegmentField.defaultVector N) H h (PhaseCornerField.speed N)

/-- On its literal wedge the source bend is uniformly nonzero. The
obtuse default condition and actual vertical-to-horizontal geometry
replace any assumed source-entrance field theorem. -/
theorem corner_squareNorm_lower {N : ℕ} (source target : Fin N → Bool) (hne : source ≠ target)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset (finish source) (tangent N) x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset (finish source) (SegmentField.tangent source target .first) x H) :
    1 / 16 ≤ squareNorm (corner source target x H h) := by
  unfold corner RationalCornerGuard.field
  split_ifs with hDen
  · apply ThreeShellObtuse.corner_profile_squareNorm_lower _ _ _ _ _ H h (PhaseCornerField.speed N)
      hPositive (by rw [tangent_squareNorm]; norm_num)
      (by have h := SegmentField.tangent_squareNorm_lower source target hne .first; linarith)
      (tangent_graph_orthogonal source target .first) hIn hOut hDen
      (speed_covers_pair source target .first)
    · have hSpeed : (1 : ℚ) ≤ PhaseCornerField.speed N := by
        unfold PhaseCornerField.speed
        exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)
      linarith
    · rw [SegmentField.default_squareNorm]
    · rw [tangent_default_dot]
      norm_num
    · rw [SegmentField.tangent_default_orthogonal]
  · rw [SegmentField.default_squareNorm]
    norm_num

/-- At the source outgoing cut, the entrance corner is precisely the
first horizontal routine. This is an identity of the full shell profiles. -/
theorem corner_outgoing_interface {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hOut : RationalCornerCut.outgoingOffset (finish source) (SegmentField.tangent source target .first) x H = 0)
    (hIn : 0 < RationalCornerCut.incomingOffset (finish source) (tangent N) x H) :
    corner source target x H h = PhaseCornerField.straightField source target .first x h := by
  have hVertex : finish source = SegmentField.start source target .first := by simp [finish]
  have hProjection := CornerInterfaces.outgoing_projection_eq_cut (SegmentField.start source target .first)
    (SegmentField.finish source target .first) (tangent N) x H (by rw [hVertex] at hOut; exact hOut)
    (by simpa [← hVertex] using ne_of_gt hIn)
  have hVelocity := (RationalCornerCut.outgoing_interface (finish source) (tangent N)
    (SegmentField.tangent source target .first) x H (PhaseCornerField.speed N) hOut (ne_of_gt hIn)).2
  unfold corner RationalCornerGuard.field
  rw [if_pos (by rw [hOut, add_zero]; exact hIn), hVelocity]
  have hNormal : RationalCornerCut.normal (finish source) (tangent N)
      (SegmentField.tangent source target .first) x H =
      OrthogonalProjection.normal (SegmentField.start source target .first) (SegmentField.finish source target .first) x := by
    rw [RationalCornerCut.normal, hVertex]
    dsimp only [SegmentField.tangent]
    rw [hProjection]
    rfl
  rw [hNormal]
  rfl

/-- At the incoming cut the actual source corner also exactly matches
the vertically normalized entrance field. -/
theorem corner_incoming_interface {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hIn : RationalCornerCut.incomingOffset (finish source) (tangent N) x H = 0)
    (hOut : 0 < RationalCornerCut.outgoingOffset (finish source) (SegmentField.tangent source target .first) x H) :
    corner source target x H h = field source x h := by
  have hProjection := CornerInterfaces.incoming_projection_eq_cut (start source) (finish source)
    (SegmentField.tangent source target .first) x H (start_ne_finish source)
    (by simpa only [difference_eq_tangent] using hIn) (ne_of_gt hOut)
  have hVelocity := (RationalCornerCut.incoming_interface (finish source) (tangent N)
    (SegmentField.tangent source target .first) x H (PhaseCornerField.speed N) hIn (ne_of_gt hOut)).2
  unfold corner RationalCornerGuard.field
  rw [if_pos (by rw [hIn, zero_add]; exact hOut), hVelocity]
  have hNormal : RationalCornerCut.normal (finish source) (tangent N)
      (SegmentField.tangent source target .first) x H =
      OrthogonalProjection.normal (start source) (finish source) x := by
    rw [RationalCornerCut.normal, ← difference_eq_tangent source, hProjection]
    rfl
  rw [hNormal]
  rfl

end EntranceField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
