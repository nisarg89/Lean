import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalBoundary
import Mathlib.Tactic

/-!
# Exact global lower/upper handoff on the incoming source cut plane

Every ordinary graph routine is already the default at this height.
A source-corner override agrees exactly with the vertical entrance there.
Conversely, every nondefault entrance value forces the source's first
phase into the actual six-route search, its literal wedge predicate, and
the active list. Thus the actual selected upper field equals the actual
lower boundary-corrected entrance on the whole cut plane, including the
case when the active list is empty. No feature-cover premise remains.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace EntranceCutGluing

open ThreeShellField

/-- The actual incoming cut plane is exactly the zero vertical offset. -/
theorem incomingOffset_at_cut {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H : ℚ) (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H = 0 := by
  rw [RationalCornerCut.incomingOffset, SourcePatchedGlobalField.vertical_relativeParameter, hHeight]
  dsimp [SourcePatchedGlobalField.entranceCut]
  ring

/-- The lower collar cutoff has vanished before this cut plane. -/
theorem boundaryPatch_eq_entrance_at_cut {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hWidth : H ≤ 1 / 2)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    EntranceBoundaryPatch.field source x h = EntranceField.field source x h := by
  apply EntranceBoundaryPatch.field_eq_entrance_above_quarter
  rw [hHeight]
  dsimp [SourcePatchedGlobalField.entranceCut]
  linarith

/-- At the source incoming cut, every ordinary graph field has already
returned to its constant default, with the gap proved from H≥24h. -/
theorem ordinary_default_at_cut {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    RoutedPhaseField.field P S u v phase x H h = SegmentField.defaultVector N := by
  apply GlobalBoundary.ordinary_field_default_of_height_far P S u v phase x H h hPositive
  have hH : 0 < H := by linarith
  have hError : 3 / 4 - x 0 = (3 / 4) * H := by
    rw [hHeight]
    dsimp [SourcePatchedGlobalField.entranceCut]
    ring
  rw [hError, abs_of_nonneg (by positivity)]
  linarith

/-- A source override on the cut plane has exactly the entrance value;
every other phase has the same constant default. -/
theorem phaseField_at_cut {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    SourcePatchedGlobalField.phaseField E u v phase x H h = EntranceField.field E.source x h ∨
      SourcePatchedGlobalField.phaseField E u v phase x H h = SegmentField.defaultVector N := by
  unfold SourcePatchedGlobalField.phaseField
  split_ifs with hSourceStart
  · rcases hSourceStart with ⟨rfl, rfl, hStart⟩
    apply Or.inl
    apply EntranceField.corner_incoming_interface E.source v x H h
      (incomingOffset_at_cut E.source x H hHeight)
    have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by simp [EntranceField.finish]
    rw [hVertex]
    change 0 < H - RoutedPhaseField.parameter E.source v .first x
    linarith
  · exact Or.inr (ordinary_default_at_cut E.predecessor E.successor u v phase x H h hPositive hGap hHeight)

/-- A nondefault vertical entrance value has normal squared radius <9h². -/
theorem entrance_active_normal {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h)
    (hActive : EntranceField.field source x h ≠ SegmentField.defaultVector N) :
    squareNorm (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x) < 9 * h ^ 2 := by
  by_contra hNot
  exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive (le_of_not_gt hNot))

/-- The active vertical tube forces the outgoing first-phase parameter
within 6h, so the actual source-corner selector takes its start branch. -/
theorem first_parameter_small {N : ℕ} (source target : Fin N → Bool) (hne : source ≠ target)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h)
    (hActive : EntranceField.field source x h ≠ SegmentField.defaultVector N) :
    |RoutedPhaseField.parameter source target .first x| ≤ 6 * h := by
  have hNormal := entrance_active_normal source x h hPositive hActive
  have hBound := RationalCornerGuard.relative_error_bound (SegmentField.tangent source target .first)
    (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x)
    h hPositive.le (SegmentField.tangent_squareNorm_lower source target hne .first) hNormal.le
  have hOrthogonal : dot (SegmentField.tangent source target .first)
      (OrthogonalProjection.difference (EntranceField.start source) (EntranceField.finish source)) = 0 := by
    rw [EntranceField.difference_eq_tangent, dot_comm]
    exact EntranceField.tangent_graph_orthogonal source target .first
  have hDot := CornerInterfaceGuards.transverse_dot_normal_at_finish (EntranceField.start source)
    (EntranceField.finish source) x (SegmentField.tangent source target .first) hOrthogonal
  rw [hDot, neg_div, abs_neg] at hBound
  have hVertex : EntranceField.finish source = SegmentField.start source target .first := by simp [EntranceField.finish]
  rw [hVertex] at hBound
  exact hBound

/-- If the entrance is nondefault on the cut, the actual active list
contains the source's outgoing first phase. This is the missing cover
proof needed when the literal global selector returns an empty list. -/
theorem active_source_mem_at_cut {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H)
    (hActive : EntranceField.field E.source x h ≠ SegmentField.defaultVector N) :
    ((E.source, E.successor E.source), Phase.first) ∈ SourcePatchedGlobalField.activeRoutes E x H h := by
  let target := E.successor E.source
  have hEdge : IsEdge E.predecessor E.successor E.source target :=
    RoutedEndpoints.source_hasOutgoing E.predecessor E.successor E.source E.sourceMoves E.firstEdgeValid
  have hParameter := first_parameter_small E.source target hEdge.2.2 x h hPositive hActive
  have hStart : RoutedPhaseField.parameter E.source target .first x < H := by
    have h := le_abs_self (RoutedPhaseField.parameter E.source target .first x)
    linarith
  have hNoIn := RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred
  have hPiece : FeatureSupport.inPiece E.predecessor E.successor E.source target .first x H := by
    simp [FeatureSupport.inPiece, hStart, PhaseAdjacency.previous, hNoIn]
  have hNormal := entrance_active_normal E.source x h hPositive hActive
  have hTube : RationalTube.ClosedTube (EndpointCaps.body x) E.source target .first
      (FeatureSupport.radius H h) 0 := by
    intro block i
    have hCoordinate := EndpointCaps.normal_coordinate_bound
      (OrthogonalProjection.normal (EntranceField.start E.source) (EntranceField.finish E.source) x)
      h hPositive.le hNormal.le (SegmentField.coordinateIndex (some (block, i)))
    rw [EntranceBoundaryPatch.normal_body, abs_sub_comm] at hCoordinate
    have hWide : 3 * h ≤ FeatureSupport.radius H h := by
      dsimp [FeatureSupport.radius]
      linarith
    have atSource : RationalTube.point E.source target .first 0 block i = RationalTube.bit (E.source i) := by
      fin_cases block <;> first | rfl | (change RationalTube.interpolateBit _ _ 0 = _; simp [RationalTube.interpolateBit])
    rw [atSource]
    exact hCoordinate.trans hWide
  have hSearch := FiniteLocalRoutes.search_complete E.predecessor E.successor (EndpointCaps.body x)
    E.source target hEdge .first _ 0 hRadius (by norm_num) (by norm_num) hTube
  have hField : SourcePatchedGlobalField.phaseField E E.source target .first x H h = EntranceField.field E.source x h := by
    rw [SourcePatchedGlobalField.phaseField, if_pos ⟨rfl, rfl, hStart⟩]
    apply EntranceField.corner_incoming_interface E.source target x H h
      (incomingOffset_at_cut E.source x H hHeight)
    have hVertex : EntranceField.finish E.source = SegmentField.start E.source target .first := by simp [EntranceField.finish]
    rw [hVertex]
    change 0 < H - RoutedPhaseField.parameter E.source target .first x
    linarith
  apply List.mem_filter.mpr
  refine ⟨hSearch, ?_⟩
  simp only [SourcePatchedGlobalField.active, decide_eq_true_eq]
  exact ⟨hPiece, by rw [hField]; exact hActive⟩

/-- Exact upper-selector/entrance agreement on the full cut hyperplane,
including empty active lists, failed guards, and all shell ties. -/
theorem upperField_eq_entrance_at_cut {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    SourcePatchedGlobalField.upperField E x H h = EntranceField.field E.source x h := by
  cases hList : SourcePatchedGlobalField.activeRoutes E x H h with
  | nil =>
      have hDefault : EntranceField.field E.source x h = SegmentField.defaultVector N := by
        by_contra hActive
        have hMem := active_source_mem_at_cut E x H h hPositive hGap hRadius hHeight hActive
        simp [hList] at hMem
      simp [SourcePatchedGlobalField.upperField, hList, hDefault]
  | cons route rest =>
      rcases route with ⟨⟨u, v⟩, phase⟩
      have hMem : ((u, v), phase) ∈ SourcePatchedGlobalField.activeRoutes E x H h := by simp [hList]
      have hActive := (List.mem_filter.mp hMem).2
      have hNotDefault : SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N := by
        have hPair := (of_decide_eq_true hActive)
        exact hPair.2
      rw [SourcePatchedGlobalField.upperField, hList]
      rcases phaseField_at_cut E u v phase x H h hPositive hGap hHeight with hEntrance | hDefault
      · exact hEntrance
      · exact False.elim (hNotDefault hDefault)

/-- The actual lower/upper global branches have exactly the same value
on their switching hyperplane, completing the boundary-entrance handoff. -/
theorem lower_eq_upper_at_cut {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hWidth : H ≤ 1 / 2) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    EntranceBoundaryPatch.field E.source x h = SourcePatchedGlobalField.upperField E x H h := by
  rw [boundaryPatch_eq_entrance_at_cut E.source x H h hWidth hHeight,
    upperField_eq_entrance_at_cut E x H h hPositive hGap hRadius hHeight]

end EntranceCutGluing
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
