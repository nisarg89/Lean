import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineLocalRouteAdjacency
import Mathlib.Tactic

/-!
# Every simultaneously active ordinary phase piece has the same value

Two successful nearby routes are equal or actual phase neighbors. Their
shared body box and the active height shell localize both longitudinal
parameters. The literal wedge tests force both routines into their common
closed corner slabs; if both tried to use distinct straight pieces,
Cauchy-Schwarz would contradict the H≥24h separation. The actual formulas
then agree by the already-proved full corner interfaces.

This removes dependence on the arbitrary first-entry ordering for the
ordinary graph candidate. The distinguished-source vertical corner and
the incoming-height gluing are separate remaining compatibility cases.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ActivePieceCompatibility

open ThreeShellField

/-- Two actual neighboring route tubes constrain every body coordinate
about their common endpoint, with the same search radius. -/
theorem neighbor_common_body_box {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (route : FiniteLocalRoutes.Route N) (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (r t t' : ℚ)
    (hTube : RationalTube.ClosedTube (EndpointCaps.body x) u v phase r t)
    (hTube' : RationalTube.ClosedTube (EndpointCaps.body x) route.1.1 route.1.2 route.2 r t') :
    ∀ block i, |EndpointCaps.body x block i -
      SegmentField.finish u v phase (SegmentField.coordinateIndex (some (block, i)))| ≤ r := by
  cases phase with
  | first =>
      simp only [PhaseAdjacency.next, Option.some.injEq] at hNext
      subst route
      intro block i
      fin_cases block
      · simpa [SegmentField.finish, SourceCollar.raisedEdge, RationalTube.point] using hTube 0 i
      · rw [SegmentField.finish, SegmentField.flatten_coordinate]
        change |EndpointCaps.body x 1 i - RationalTube.bit (u i)| ≤ r
        exact hTube 1 i
      · rw [SegmentField.finish, SegmentField.flatten_coordinate]
        change |EndpointCaps.body x 2 i - RationalTube.interpolateBit (u i) (v i) 1| ≤ r
        have hv : |EndpointCaps.body x 2 i - RationalTube.bit (v i)| ≤ r := hTube' 2 i
        simpa [RationalTube.interpolateBit] using hv
  | middle =>
      simp only [PhaseAdjacency.next, Option.some.injEq] at hNext
      subst route
      intro block i
      fin_cases block
      · simpa [SegmentField.finish, SourceCollar.raisedEdge, RationalTube.point] using hTube 0 i
      · rw [SegmentField.finish, SegmentField.flatten_coordinate]
        change |EndpointCaps.body x 1 i - RationalTube.interpolateBit (u i) (v i) 1| ≤ r
        have hv : |EndpointCaps.body x 1 i - RationalTube.bit (v i)| ≤ r := hTube' 1 i
        simpa [RationalTube.interpolateBit] using hv
      · rw [SegmentField.finish, SegmentField.flatten_coordinate]
        change |EndpointCaps.body x 2 i - RationalTube.bit (v i)| ≤ r
        exact hTube' 2 i
  | last =>
      by_cases hOut : RoutedEndpoints.HasOutgoing P S v
      · simp only [PhaseAdjacency.next, if_pos hOut, Option.some.injEq] at hNext
        subst route
        intro block i
        fin_cases block
        · simpa [PhaseAdjacency.vertex, SourceCollar.entrance, RationalTube.point] using hTube' 0 i
        · rw [SegmentField.finish, SegmentField.flatten_coordinate]
          change |EndpointCaps.body x 1 i - RationalTube.bit (v i)| ≤ r
          exact hTube 1 i
        · rw [SegmentField.finish, SegmentField.flatten_coordinate]
          change |EndpointCaps.body x 2 i - RationalTube.bit (v i)| ≤ r
          exact hTube 2 i
      · simp [PhaseAdjacency.next, hOut] at hNext

/-- The common body box can also be lifted using an independently
known active height bound, as needed when the incoming piece is the
vertical-source override and the outgoing piece is ordinary. -/
theorem neighbor_common_box_of_height {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (route : FiniteLocalRoutes.Route N) (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (r t t' : ℚ)
    (hTube : RationalTube.ClosedTube (EndpointCaps.body x) u v phase r t)
    (hTube' : RationalTube.ClosedTube (EndpointCaps.body x) route.1.1 route.1.2 route.2 r t')
    (hHeight : |3 / 4 - x 0| ≤ r) :
    ∀ index, |x index - SegmentField.finish u v phase index| ≤ r := by
  have hBody := neighbor_common_body_box P S u v phase route hNext x r t t' hTube hTube'
  intro index
  refine Fin.cases ?_ (fun j => ?_) index
  · rw [GlobalBoundary.graph_finish_height, abs_sub_comm]
    exact hHeight
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ := by
      exact congrArg Fin.succ (finProdFinEquiv.apply_symm_apply j)
    simpa only [EndpointCaps.body, hIndex] using hBody coordinate.1 coordinate.2

/-- A nondefault ordinary piece is inside the actual graph's height
shell, regardless of which of its start/straight/finish branches was used. -/
theorem active_height {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    |3 / 4 - x 0| < 3 * h := by
  by_contra hNot
  exact hActive (GlobalBoundary.ordinary_field_default_of_height_far P S u v phase x H h hPositive (le_of_not_gt hNot))

/-- The body lookup box plus the actual active height shell give the
full rational vector box used by the dimension-free parameter estimates. -/
theorem neighbor_common_box {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (route : FiniteLocalRoutes.Route N) (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h r t t' : ℚ) (hPositive : 0 < h) (hRadiusWide : 3 * h ≤ r)
    (hTube : RationalTube.ClosedTube (EndpointCaps.body x) u v phase r t)
    (hTube' : RationalTube.ClosedTube (EndpointCaps.body x) route.1.1 route.1.2 route.2 r t')
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ∀ index, |x index - SegmentField.finish u v phase index| ≤ r := by
  have hBody := neighbor_common_body_box P S u v phase route hNext x r t t' hTube hTube'
  have hHeight := active_height P S u v phase x H h hPositive hActive
  intro index
  refine Fin.cases ?_ (fun j => ?_) index
  · rw [GlobalBoundary.graph_finish_height, abs_sub_comm]
    exact hHeight.le.trans hRadiusWide
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ := by
      exact congrArg Fin.succ (finProdFinEquiv.apply_symm_apply j)
    simpa only [EndpointCaps.body, hIndex] using hBody coordinate.1 coordinate.2

/-- Actual neighboring active pieces must both use their common corner
slabs and hence have precisely equal rational output vectors. -/
theorem neighbor_active_fields_agree {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h r : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hWidth : 2 * H ≤ 1) (hLocalWidth : H + 2 * r < 1)
    (hBox : ∀ i, |x i - SegmentField.finish u v phase i| ≤ r)
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hPiece' : FeatureSupport.inPiece P S route.1.1 route.1.2 route.2 x H)
    (hActive' : RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h ≠ SegmentField.defaultVector N) :
    RoutedPhaseField.field P S u v phase x H h =
      RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h := by
  obtain ⟨hEdge', hBlocks, hVertex⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
  have hPrevious := NeighborFieldGluing.previous_of_next P S u v hEdge phase route hNext
  have hIncomingParameter := ParameterEstimates.parameter_finish_box u v hEdge.2.2 phase x r hBox
  have hOutgoingBox : ∀ i, |x i - SegmentField.start route.1.1 route.1.2 route.2 i| ≤ r := by
    simpa only [← hVertex] using hBox
  have hOutgoingParameter := ParameterEstimates.parameter_start_box route.1.1 route.1.2 hEdge'.2.2 route.2 x r hOutgoingBox
  rw [abs_le] at hIncomingParameter hOutgoingParameter
  have hNotStart : ¬ RoutedPhaseField.parameter u v phase x < H := by linarith
  have hNotFinish' : ¬ 1 - H < RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x := by linarith
  by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
  · have hOther : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x ≤ H := by
      unfold FeatureSupport.inPiece at hPiece
      rw [if_neg hNotStart, if_pos hFinish, hNext] at hPiece
      rw [hVertex] at hPiece
      change 0 ≤ H - RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x at hPiece
      linarith
    exact NeighborFieldGluing.adjacent_fields_agree P S u v hEdge phase route hNext x H h
      hPositive hGap hWidth hFinish.le hOther
  · have hStart' : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x < H := by
      by_contra hNotStart'
      have hStraight : RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h =
          PhaseCornerField.straightField route.1.1 route.1.2 route.2 x h := by
        simp [RoutedPhaseField.field, hNotStart', hNotFinish']
      rw [hStraight] at hActive'
      have hNormal := FeatureSupport.straight_nondefault_normal route.1.1 route.1.2 route.2 x h hPositive hActive'
      have hNear := ParameterEstimates.incoming_parameter_of_two_normals u v route.1.1 route.1.2
        hEdge.2.2 phase route.2 hBlocks hVertex x h hPositive.le hNormal.le
      rw [abs_le] at hNear
      have hNotFinish := le_of_not_gt hFinish
      linarith
    have hIncomingSlab : 1 - H ≤ RoutedPhaseField.parameter u v phase x := by
      unfold FeatureSupport.inPiece at hPiece'
      rw [if_pos hStart', hPrevious, ← hVertex] at hPiece'
      unfold RationalCornerCut.incomingOffset at hPiece'
      change 0 ≤ RationalCornerCut.relativeParameter (SegmentField.finish u v phase)
        (OrthogonalProjection.difference (SegmentField.start u v phase)
          (SegmentField.finish u v phase)) x + H at hPiece'
      rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hEdge.2.2 phase)] at hPiece'
      change 0 ≤ RoutedPhaseField.parameter u v phase x - 1 + H at hPiece'
      linarith
    exact NeighborFieldGluing.adjacent_fields_agree P S u v hEdge phase route hNext x H h
      hPositive hGap hWidth hIncomingSlab hStart'.le

/-- Any two actual active records of the ordinary six-query global
candidate have exactly the same value. Arbitrary search ordering does
not affect the mathematical field. -/
theorem all_active_pieces_agree {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hMem : ((u, v), phase) ∈ GlobalFieldCandidate.activeRoutes P S x H h)
    (hMem' : ((u', v'), phase') ∈ GlobalFieldCandidate.activeRoutes P S x H h) :
    RoutedPhaseField.field P S u v phase x H h = RoutedPhaseField.field P S u' v' phase' x H h := by
  obtain ⟨hSearch, hPiece, hActive⟩ := (GlobalFieldCandidate.mem_activeRoutes_iff P S x u v phase H h).mp hMem
  obtain ⟨hSearch', hPiece', hActive'⟩ := (GlobalFieldCandidate.mem_activeRoutes_iff P S x u' v' phase' H h).mp hMem'
  obtain ⟨_, hEdge, t, _, _, hTube⟩ := (FiniteLocalRoutes.mem_search_iff P S (EndpointCaps.body x) u v phase _).mp hSearch
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ := (FiniteLocalRoutes.mem_search_iff P S (EndpointCaps.body x) u' v' phase' _).mp hSearch'
  have hRadiusWide : 3 * h ≤ FeatureSupport.radius H h := by
    dsimp [FeatureSupport.radius]
    have hH : 0 < H := by linarith
    linarith
  rcases LocalRouteAdjacency.equal_or_neighbors P S (EndpointCaps.body x) u v u' v' phase phase'
      _ hRadius hSearch hSearch' with hSame | hForward | hBackward
  · cases hSame
    rfl
  · have hBox := neighbor_common_box P S u v phase ((u', v'), phase') hForward x H h _ t t'
      hPositive hRadiusWide hTube hTube' hActive
    exact neighbor_active_fields_agree P S u v hEdge phase ((u', v'), phase') hForward x H h _
      hPositive hGap hWidth hLocalWidth hBox hPiece hPiece' hActive'
  · have hBox := neighbor_common_box P S u' v' phase' ((u, v), phase) hBackward x H h _ t' t
      hPositive hRadiusWide hTube' hTube hActive'
    exact (neighbor_active_fields_agree P S u' v' hEdge' phase' ((u, v), phase) hBackward x H h _
      hPositive hGap hWidth hLocalWidth hBox hPiece' hPiece hActive).symm

end ActivePieceCompatibility
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
