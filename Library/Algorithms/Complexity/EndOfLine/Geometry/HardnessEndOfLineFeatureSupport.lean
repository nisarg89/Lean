import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineRoutedPhaseField
import Mathlib.Tactic

/-!
# Active local phase fields are found by the six-query route search

A corner shortcut is farther from the original polygon than its shell
width. The lookup radius is therefore the explicit larger radius
R=H/2+3h. The wedge test below excludes extrapolated corner formulas.
A nondefault routine passing that test is proved close to an actual point
of its own original phase, so the existing two-pointer/six-phase search
finds it. This supplies a concrete global-to-local support proof without
iterating over exponentially many graph vertices.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace FeatureSupport

open ThreeShellField

/-- The larger original-route lookup radius includes the shortcut cuts. -/
def radius (H h : ℚ) : ℚ := H / 2 + 3 * h

/-- The longitudinal selector already checks one corner offset. The
other is checked literally here; endpoint caps need no extra pointer or
geometry premise. -/
def inPiece {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ) : Prop :=
  let t := RoutedPhaseField.parameter u v phase x
  if t < H then
    match PhaseAdjacency.previous P S u v phase with
    | none => True
    | some route => 0 ≤ RationalCornerCut.incomingOffset (SegmentField.start u v phase)
        (SegmentField.tangent route.1.1 route.1.2 route.2) x H
  else if 1 - H < t then
    match PhaseAdjacency.next P S u v phase with
    | none => True
    | some route => 0 ≤ RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
        (SegmentField.tangent route.1.1 route.1.2 route.2) x H
  else True

instance inPieceDecidable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ) :
    Decidable (inPiece P S u v phase x H) := by
  unfold inPiece
  dsimp only
  split_ifs <;> first | (split <;> infer_instance) | infer_instance

/-- Every nondefault straight profile is strictly inside its final shell. -/
theorem straight_nondefault_normal {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h)
    (hActive : PhaseCornerField.straightField u v phase x h ≠ SegmentField.defaultVector N) :
    squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) < 9 * h ^ 2 := by
  by_contra hNot
  exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive (le_of_not_gt hNot))

/-- A nondefault guarded corner is inside its actual shortcut tube. -/
theorem corner_nondefault_normal {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hActive : PhaseCornerField.field vertex u v u' v' phase phase' x H h ≠ SegmentField.defaultVector N) :
    squareNorm (RationalCornerCut.normal vertex (SegmentField.tangent u v phase)
      (SegmentField.tangent u' v' phase') x H) < 9 * h ^ 2 := by
  unfold PhaseCornerField.field RationalCornerGuard.field at hActive
  split_ifs at hActive
  · by_contra hNot
    exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive (le_of_not_gt hNot))
  · exact False.elim (hActive rfl)

/-- A nondefault endpoint taper cannot be behind its outward cut plane,
and its underlying straight profile must be radially active. -/
theorem taper_nondefault {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h d : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hActive : EndpointCaps.taper (PhaseCornerField.straightField u v phase x h)
      (SegmentField.defaultVector N) H d ≠ SegmentField.defaultVector N) :
    -H < d ∧ squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) < 9 * h ^ 2 := by
  constructor
  · by_contra hNot
    exact hActive (EndpointCaps.taper_outward _ _ H d hH (le_of_not_gt hNot))
  · apply straight_nondefault_normal u v phase x h hPositive
    intro hSame
    rw [hSame, EndpointCaps.taper_same] at hActive
    exact hActive rfl

/-- A convex shortcut of two half-coordinate directions stays within H/2
of its actual common vertex, including every corner mixture parameter. -/
theorem cutPoint_coordinate_bound {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ)
    (hH : 0 ≤ H)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset vertex incoming x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset vertex outgoing x H)
    (hDen : 0 < RationalCornerCut.incomingOffset vertex incoming x H +
      RationalCornerCut.outgoingOffset vertex outgoing x H)
    (hIncoming : ∀ i, |incoming i| ≤ 1 / 2) (hOutgoing : ∀ i, |outgoing i| ≤ 1 / 2) (i : Fin D) :
    |RationalCornerCut.cutPoint vertex incoming outgoing x H i - vertex i| ≤ H / 2 := by
  let a := RationalCornerCut.alpha vertex incoming outgoing x H
  have hA := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hIn hOut hDen
  have hHa : 0 ≤ H * a := mul_nonneg hH hA.1
  have hHb : 0 ≤ H * (1 - a) := mul_nonneg hH (by linarith [hA.2])
  have hIdentity : RationalCornerCut.cutPoint vertex incoming outgoing x H i - vertex i =
      H * (1 - a) * outgoing i - H * a * incoming i := by
    dsimp [RationalCornerCut.cutPoint, a]
    ring
  rw [hIdentity]
  calc
    _ ≤ |H * (1 - a) * outgoing i| + |H * a * incoming i| := abs_sub _ _
    _ = H * (1 - a) * |outgoing i| + H * a * |incoming i| := by
      rw [abs_mul (H * (1 - a)) (outgoing i), abs_mul (H * a) (incoming i),
        abs_of_nonneg hHa, abs_of_nonneg hHb]
    _ ≤ H * (1 - a) * (1 / 2) + H * a * (1 / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hOutgoing i) hHb)
        (mul_le_mul_of_nonneg_left (hIncoming i) hHa)
    _ = _ := by ring

/-- An active guarded corner in its actual wedge lies in the larger box
of its actual vertex, which is itself a point on either incident phase. -/
theorem corner_box {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hDen : 0 < RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H +
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hActive : PhaseCornerField.field vertex u v u' v' phase phase' x H h ≠ SegmentField.defaultVector N) :
    ∀ i, |x i - vertex i| ≤ radius H h := by
  have hNormal := corner_nondefault_normal vertex u v u' v' phase phase' x H h hPositive hActive
  intro i
  have hCut := cutPoint_coordinate_bound vertex (SegmentField.tangent u v phase)
    (SegmentField.tangent u' v' phase') x H hH hIn hOut hDen
    (PhaseCornerField.tangent_coordinate_bound u v phase)
    (PhaseCornerField.tangent_coordinate_bound u' v' phase') i
  have hNorm := EndpointCaps.normal_coordinate_bound
    (RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H)
    h hPositive.le hNormal.le i
  have hIdentity : x i - vertex i =
      RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i - vertex i -
        RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i := by
    dsimp [RationalCornerCut.normal, OrthogonalProjection.difference]
    ring
  rw [hIdentity]
  exact (abs_sub _ _).trans (add_le_add hCut hNorm)

/-- Every active start routine passing its literal wedge test lies in the
larger-radius box of the start of its own original phase. -/
theorem start_box {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hStart : RoutedPhaseField.parameter u v phase x < H)
    (hPiece : inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.startRoutine P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ∀ i, |x i - SegmentField.start u v phase i| ≤ radius H h := by
  unfold inPiece at hPiece
  rw [if_pos hStart] at hPiece
  cases hPrevious : PhaseAdjacency.previous P S u v phase with
  | none =>
      rw [RoutedPhaseField.startRoutine, hPrevious] at hActive
      obtain ⟨hLow, hNormal⟩ := taper_nondefault u v phase x H h _ hH hPositive hActive
      apply EndpointCaps.start_box u v phase x H h hH.le hPositive.le _ hNormal.le
      rw [abs_le]
      exact ⟨hLow.le, hStart.le⟩
  | some route =>
      rw [hPrevious] at hPiece
      rw [RoutedPhaseField.startRoutine, hPrevious] at hActive
      have hOut : 0 < RationalCornerCut.outgoingOffset (SegmentField.start u v phase)
          (SegmentField.tangent u v phase) x H := by
        change 0 < H - RoutedPhaseField.parameter u v phase x
        linarith
      exact corner_box _ route.1.1 route.1.2 u v route.2 phase x H h hH.le hPositive
        hPiece hOut.le (by linarith) hActive

/-- The analogous finish support proof includes the rebase t−1. -/
theorem finish_box {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hStart : ¬ RoutedPhaseField.parameter u v phase x < H)
    (hFinish : 1 - H < RoutedPhaseField.parameter u v phase x)
    (hPiece : inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.finishRoutine P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ∀ i, |x i - SegmentField.finish u v phase i| ≤ radius H h := by
  unfold inPiece at hPiece
  rw [if_neg hStart, if_pos hFinish] at hPiece
  cases hNext : PhaseAdjacency.next P S u v phase with
  | none =>
      rw [RoutedPhaseField.finishRoutine, hNext] at hActive
      obtain ⟨hLow, hNormal⟩ := taper_nondefault u v phase x H h _ hH hPositive hActive
      apply EndpointCaps.finish_box u v phase x H h hH.le hPositive.le _ hNormal.le
      change -H < 1 - RoutedPhaseField.parameter u v phase x at hLow
      change |RoutedPhaseField.parameter u v phase x - 1| ≤ H
      rw [abs_le]
      constructor <;> linarith
  | some route =>
      rw [hNext] at hPiece
      rw [RoutedPhaseField.finishRoutine, hNext] at hActive
      have hIn : 0 < RationalCornerCut.incomingOffset (SegmentField.finish u v phase)
          (SegmentField.tangent u v phase) x H := by
        unfold RationalCornerCut.incomingOffset SegmentField.tangent
        rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hEdge.2.2 phase)]
        change 0 < RoutedPhaseField.parameter u v phase x - 1 + H
        linarith
      exact corner_box _ u v route.1.1 route.1.2 phase route.2 x H h hH.le hPositive
        hIn.le hPiece (by linarith) hActive

/-- The literal finite search finds every retained nondefault phase
routine in its actual piece, including the entire rational shortcut tube. -/
theorem active_route_mem_search {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hRadius : radius H h < 1 / 4)
    (hPiece : inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ((u, v), phase) ∈ FiniteLocalRoutes.search P S (EndpointCaps.body x) (radius H h) := by
  unfold RoutedPhaseField.field at hActive
  dsimp only at hActive
  split_ifs at hActive with hStart hFinish
  · have hBox := start_box P S u v phase x H h hH hPositive hStart hPiece hActive
    apply FiniteLocalRoutes.search_complete P S (EndpointCaps.body x) u v hEdge phase _ 0 hRadius (by norm_num) (by norm_num)
    intro block i
    have h := hBox (SegmentField.coordinateIndex (some (block, i)))
    simpa only [EndpointCaps.body, ← PhaseAdjacency.point_coordinate u v phase 0,
      OrthogonalProjection.point, zero_mul, add_zero] using h
  · have hBox := finish_box P S u v hEdge phase x H h hH hPositive hStart hFinish hPiece hActive
    apply FiniteLocalRoutes.search_complete P S (EndpointCaps.body x) u v hEdge phase _ 1 hRadius (by norm_num) (by norm_num)
    intro block i
    have h := hBox (SegmentField.coordinateIndex (some (block, i)))
    have hEnd : OrthogonalProjection.point (SegmentField.start u v phase) (SegmentField.finish u v phase) 1 =
        SegmentField.finish u v phase := by
      funext j
      dsimp [OrthogonalProjection.point, OrthogonalProjection.difference]
      ring
    simpa only [EndpointCaps.body, ← PhaseAdjacency.point_coordinate u v phase 1, hEnd] using h
  · have hNormal := straight_nondefault_normal u v phase x h hPositive hActive
    let t := RoutedPhaseField.parameter u v phase x
    have ht0 : 0 ≤ t := le_trans hH.le (le_of_not_gt hStart)
    have ht1 : t ≤ 1 := by
      have h := le_of_not_gt hFinish
      dsimp [t]
      linarith
    apply FiniteLocalRoutes.search_complete P S (EndpointCaps.body x) u v hEdge phase _ t hRadius ht0 ht1
    intro block i
    have hCoord := EndpointCaps.normal_coordinate_bound
      (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x)
      h hPositive.le hNormal.le (SegmentField.coordinateIndex (some (block, i)))
    have hRadiusWide : 3 * h ≤ radius H h := by dsimp [radius]; linarith
    have hAbs : |EndpointCaps.body x block i - RationalTube.point u v phase t block i| =
        |OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x
          (SegmentField.coordinateIndex (some (block, i)))| := by
      rw [← PhaseAdjacency.point_coordinate u v phase t]
      dsimp [EndpointCaps.body, OrthogonalProjection.normal, OrthogonalProjection.projection,
        OrthogonalProjection.difference, t, RoutedPhaseField.parameter]
      exact abs_sub_comm _ _
    rw [hAbs]
    exact hCoord.trans hRadiusWide

end FeatureSupport
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
