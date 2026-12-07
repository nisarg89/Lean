import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineBodyParameterEstimates
import Mathlib.Tactic

/-!
# Candidate compatibility when only one piece is nondefault

A default candidate must not shadow another nondefault candidate when the
mathematical selector drops its value-equality optimization. The earlier
active/active theorem is strengthened here to every two successful actual
piece candidates whenever at least one is nondefault. The source override
uses its stronger body-only route separation; ordinary neighbors use the
symmetric two-normal parameter estimate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace CandidateCompatibility

open ThreeShellField

/-- The symmetric orthogonal-line estimate: the incoming shell normal
bounds the outgoing start parameter. -/
theorem outgoing_parameter_of_incoming_normal {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (hVertex : SegmentField.finish u v phase = SegmentField.start u' v' phase')
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hNonnegative : 0 ≤ h)
    (hNormal : squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) ≤ 9 * h ^ 2) :
    |RoutedPhaseField.parameter u' v' phase' x| ≤ 6 * h := by
  have hBound := RationalCornerGuard.relative_error_bound (SegmentField.tangent u' v' phase')
    (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x)
    h hNonnegative (SegmentField.tangent_squareNorm_lower u' v' hne' phase') hNormal
  have hOrthogonal : dot (SegmentField.tangent u' v' phase') (SegmentField.tangent u v phase) = 0 := by
    rw [dot_comm]
    exact PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks
  have hDot := CornerInterfaceGuards.transverse_dot_normal_at_finish (SegmentField.start u v phase)
    (SegmentField.finish u v phase) x (SegmentField.tangent u' v' phase') hOrthogonal
  rw [hDot, neg_div, abs_neg, hVertex] at hBound
  exact hBound

/-- The ordinary neighbor compatibility proof also works if only the
incoming piece is nondefault. -/
theorem neighbor_agree_of_incoming_active {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h r : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hWidth : 2 * H ≤ 1) (hLocalWidth : H + 2 * r < 1)
    (hBox : ∀ i, |x i - SegmentField.finish u v phase i| ≤ r)
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hPiece' : FeatureSupport.inPiece P S route.1.1 route.1.2 route.2 x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    RoutedPhaseField.field P S u v phase x H h = RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h := by
  obtain ⟨hEdge', hBlocks, hVertex⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
  have hPrevious := NeighborFieldGluing.previous_of_next P S u v hEdge phase route hNext
  have hInParameter := ParameterEstimates.parameter_finish_box u v hEdge.2.2 phase x r hBox
  have hOutBox : ∀ i, |x i - SegmentField.start route.1.1 route.1.2 route.2 i| ≤ r := by simpa only [← hVertex] using hBox
  have hOutParameter := ParameterEstimates.parameter_start_box route.1.1 route.1.2 hEdge'.2.2 route.2 x r hOutBox
  rw [abs_le] at hInParameter hOutParameter
  have hNotStart : ¬ RoutedPhaseField.parameter u v phase x < H := by linarith
  by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
  · have hOther : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x ≤ H := by
      unfold FeatureSupport.inPiece at hPiece
      rw [if_neg hNotStart, if_pos hFinish, hNext, hVertex] at hPiece
      change 0 ≤ H - RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x at hPiece
      linarith
    exact NeighborFieldGluing.adjacent_fields_agree P S u v hEdge phase route hNext x H h hPositive hGap hWidth hFinish.le hOther
  · have hStraight : RoutedPhaseField.field P S u v phase x H h = PhaseCornerField.straightField u v phase x h := by
      simp [RoutedPhaseField.field, hNotStart, hFinish]
    rw [hStraight] at hActive
    have hNormal := FeatureSupport.straight_nondefault_normal u v phase x h hPositive hActive
    have hOutNear := outgoing_parameter_of_incoming_normal u v route.1.1 route.1.2 hEdge'.2.2 phase route.2
      hBlocks hVertex x h hPositive.le hNormal.le
    have hStart' : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x < H := by
      have h := le_abs_self (RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x)
      linarith
    have hIncomingSlab : 1 - H ≤ RoutedPhaseField.parameter u v phase x := by
      unfold FeatureSupport.inPiece at hPiece'
      rw [if_pos hStart', hPrevious, ← hVertex] at hPiece'
      change 0 ≤ RationalCornerCut.relativeParameter (SegmentField.finish u v phase)
        (SegmentField.tangent u v phase) x + H at hPiece'
      unfold SegmentField.tangent at hPiece'
      rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hEdge.2.2 phase)] at hPiece'
      change 0 ≤ RoutedPhaseField.parameter u v phase x - 1 + H at hPiece'
      linarith
    exact NeighborFieldGluing.adjacent_fields_agree P S u v hEdge phase route hNext x H h hPositive hGap hWidth hIncomingSlab hStart'.le

/-- Any two successful ordinary piece candidates agree if either one is
nondefault. This includes candidate/default transitions. -/
theorem ordinary_candidates_agree {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hSearch : ((u, v), phase) ∈ FiniteLocalRoutes.search P S (EndpointCaps.body x) (FeatureSupport.radius H h))
    (hSearch' : ((u', v'), phase') ∈ FiniteLocalRoutes.search P S (EndpointCaps.body x) (FeatureSupport.radius H h))
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hPiece' : FeatureSupport.inPiece P S u' v' phase' x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N ∨
      RoutedPhaseField.field P S u' v' phase' x H h ≠ SegmentField.defaultVector N) :
    RoutedPhaseField.field P S u v phase x H h = RoutedPhaseField.field P S u' v' phase' x H h := by
  obtain ⟨_, hEdge, t, _, _, hTube⟩ := (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u v phase _).mp hSearch
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ := (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u' v' phase' _).mp hSearch'
  have hWide : 3 * h ≤ FeatureSupport.radius H h := by dsimp [FeatureSupport.radius]; linarith
  have hHeight : |3 / 4 - x 0| ≤ FeatureSupport.radius H h := by
    rcases hActive with hLeft | hRight
    · exact (ActivePieceCompatibility.active_height P S u v phase x H h hPositive hLeft).le.trans hWide
    · exact (ActivePieceCompatibility.active_height P S u' v' phase' x H h hPositive hRight).le.trans hWide
  rcases LocalRouteAdjacency.equal_or_neighbors P S (EndpointCaps.body x) u v u' v' phase phase'
      _ hRadius hSearch hSearch' with hSame | hForward | hBackward
  · cases hSame
    rfl
  · have hBox := ActivePieceCompatibility.neighbor_common_box_of_height P S u v phase ((u', v'), phase')
      hForward x _ t t' hTube hTube' hHeight
    rcases hActive with hLeft | hRight
    · exact neighbor_agree_of_incoming_active P S u v hEdge phase ((u', v'), phase') hForward x H h _
        hPositive hGap hWidth hLocalWidth hBox hPiece hPiece' hLeft
    · exact ActivePieceCompatibility.neighbor_active_fields_agree P S u v hEdge phase ((u', v'), phase') hForward x H h _
        hPositive hGap hWidth hLocalWidth hBox hPiece hPiece' hRight
  · have hBox := ActivePieceCompatibility.neighbor_common_box_of_height P S u' v' phase' ((u, v), phase)
      hBackward x _ t' t hTube' hTube hHeight
    rcases hActive with hLeft | hRight
    · exact (ActivePieceCompatibility.neighbor_active_fields_agree P S u' v' hEdge' phase' ((u, v), phase) hBackward x H h _
        hPositive hGap hWidth hLocalWidth hBox hPiece' hPiece hLeft).symm
    · exact (neighbor_agree_of_incoming_active P S u' v' hEdge' phase' ((u, v), phase) hBackward x H h _
        hPositive hGap hWidth hLocalWidth hBox hPiece' hPiece hRight).symm

/-- The actual patched candidates satisfy the same stronger theorem,
including a default candidate paired with the source override. -/
theorem patched_candidates_agree {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hSearch : ((u, v), phase) ∈ FiniteLocalRoutes.search E.predecessor E.successor (EndpointCaps.body x) (FeatureSupport.radius H h))
    (hSearch' : ((u', v'), phase') ∈ FiniteLocalRoutes.search E.predecessor E.successor (EndpointCaps.body x) (FeatureSupport.radius H h))
    (hPiece : FeatureSupport.inPiece E.predecessor E.successor u v phase x H)
    (hPiece' : FeatureSupport.inPiece E.predecessor E.successor u' v' phase' x H)
    (hActive : SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N ∨
      SourcePatchedGlobalField.phaseField E u' v' phase' x H h ≠ SegmentField.defaultVector N) :
    SourcePatchedGlobalField.phaseField E u v phase x H h = SourcePatchedGlobalField.phaseField E u' v' phase' x H h := by
  by_cases hOverride : u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase x < H
  · rcases hOverride with ⟨rfl, rfl, hStart⟩
    have hSame := BodyParameterEstimates.source_override_unique_search E v u' v' phase' x H h
      hPositive hGap hRadius hLocalWidth hStart hSearch hSearch'
    cases hSame
    rfl
  · by_cases hOverride' : u' = E.source ∧ phase' = .first ∧ RoutedPhaseField.parameter u' v' phase' x < H
    · rcases hOverride' with ⟨rfl, rfl, hStart'⟩
      have hSame := BodyParameterEstimates.source_override_unique_search E v' u v phase x H h
        hPositive hGap hRadius hLocalWidth hStart' hSearch' hSearch
      cases hSame
      rfl
    · rw [SourcePatchedGlobalField.phaseField, if_neg hOverride,
        SourcePatchedGlobalField.phaseField, if_neg hOverride'] at hActive ⊢
      exact ordinary_candidates_agree E.predecessor E.successor x u v u' v' phase phase' H h
        hPositive hGap hWidth hRadius hLocalWidth hSearch hSearch' hPiece hPiece' hActive

end CandidateCompatibility
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
