import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineSourcePieceCompatibility
import Mathlib.Tactic

/-!
# The finite upper selector finds every actual source-patched active piece

Ordinary pieces use the earlier full support theorem. For the source
corner the incoming direction is vertical, so it contributes zero to every
body-coordinate shortcut error; the same radius H/2+3h still suffices.
Consequently every nondefault retained phase piece in the upper region is
found and all active pieces give exactly the literal selected upper value.
This closes both feature coverage and selection compatibility for the
actual source-patched formula, independently of numerical Lipschitz bounds.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SourceFeatureSupport

open ThreeShellField

/-- A nondefault source corner, like every actual guarded corner, is
strictly inside its last shell. -/
theorem source_corner_active_normal {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hActive : EntranceField.corner source target x H h ≠ SegmentField.defaultVector N) :
    squareNorm (RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) x H) < 9 * h ^ 2 := by
  unfold EntranceField.corner RationalCornerGuard.field at hActive
  split_ifs at hActive
  · by_contra hNot
    exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive (le_of_not_gt hNot))
  · exact False.elim (hActive rfl)

/-- The vertical incoming tangent changes no body coordinate, so the
source shortcut satisfies the same H/2 body-error bound as graph corners. -/
theorem source_corner_body_box {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H)
    (hOut : 0 < RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) x H)
    (hActive : EntranceField.corner source target x H h ≠ SegmentField.defaultVector N) :
    RationalJunctions.VertexTube (EndpointCaps.body x) source (FeatureSupport.radius H h) := by
  let vertex := EntranceField.finish source
  let incoming := EntranceField.tangent N
  let outgoing := SegmentField.tangent source target .first
  let a := RationalCornerCut.alpha vertex incoming outgoing x H
  let normal := RationalCornerCut.normal vertex incoming outgoing x H
  have hAlpha := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hIn hOut.le (by linarith)
  have hNormal := source_corner_active_normal source target x H h hPositive hActive
  intro block i
  let index := SegmentField.coordinateIndex (some (block, i))
  have hIncoming : incoming index = 0 := by simp [incoming, index, EntranceField.tangent, SegmentField.coordinateIndex]
  have hVertex : vertex index = RationalTube.bit (source i) := by
    simp [vertex, index, EntranceField.finish, PhaseAdjacency.vertex, SourceCollar.entrance]
  have hCut : |RationalCornerCut.cutPoint vertex incoming outgoing x H index - vertex index| ≤ H / 2 := by
    have hIdentity : RationalCornerCut.cutPoint vertex incoming outgoing x H index - vertex index =
        H * (1 - a) * outgoing index := by
      dsimp [RationalCornerCut.cutPoint, a]
      rw [hIncoming]
      ring
    have hFactor : 0 ≤ H * (1 - a) := mul_nonneg hH (sub_nonneg.mpr hAlpha.2)
    rw [hIdentity, abs_mul, abs_of_nonneg hFactor]
    have hBound := mul_le_mul_of_nonneg_left
      (PhaseCornerField.tangent_coordinate_bound source target .first index)
      hFactor
    have hHA : 0 ≤ H * a := mul_nonneg hH hAlpha.1
    change H * (1 - a) * |outgoing index| ≤ H * (1 - a) * (1 / 2) at hBound
    nlinarith only [hBound, hHA]
  have hN := EndpointCaps.normal_coordinate_bound normal h hPositive.le hNormal.le index
  have hIdentity : EndpointCaps.body x block i - RationalTube.bit (source i) =
      (RationalCornerCut.cutPoint vertex incoming outgoing x H index - vertex index) - normal index := by
    rw [← hVertex]
    dsimp [normal, RationalCornerCut.normal, OrthogonalProjection.difference, EndpointCaps.body, index]
    ring
  rw [hIdentity]
  exact (abs_sub _ _).trans (add_le_add hCut hN)

/-- Every actual upper nondefault retained piece is found by the fixed
six-route search, including the source corner replacing the old cap. -/
theorem phaseField_active_found {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hPiece : FeatureSupport.inPiece E.predecessor E.successor u v phase x H)
    (hActive : SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N) :
    ((u, v), phase) ∈ SourcePatchedGlobalField.activeRoutes E x H h := by
  have hH : 0 < H := by linarith
  have hSearch : ((u, v), phase) ∈ FiniteLocalRoutes.search E.predecessor E.successor
      (EndpointCaps.body x) (FeatureSupport.radius H h) := by
    by_cases hOverride : u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase x < H
    · rcases hOverride with ⟨rfl, rfl, hStart⟩
      rw [SourcePatchedGlobalField.phaseField, if_pos ⟨rfl, rfl, hStart⟩] at hActive
      have hIn := SourcePatchedGlobalField.vertical_offset_nonnegative E.source x H hHeight
      have hOut : 0 < RationalCornerCut.outgoingOffset (EntranceField.finish E.source)
          (SegmentField.tangent E.source v .first) x H := by
        have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by simp [EntranceField.finish]
        rw [hVertex]
        change 0 < H - RoutedPhaseField.parameter E.source v .first x
        linarith
      have hBox := source_corner_body_box E.source v x H h hH.le hPositive hIn hOut hActive
      apply FiniteLocalRoutes.search_complete E.predecessor E.successor (EndpointCaps.body x)
        E.source v hEdge .first _ 0 hRadius (by norm_num) (by norm_num)
      intro block i
      have hPoint (b : Fin 3) : RationalTube.point E.source v .first 0 b i = RationalTube.bit (E.source i) := by
        refine Fin.cases rfl (fun next => ?_) b
        refine Fin.cases rfl (fun _ => ?_) next
        simp only [RationalTube.point, Fin.cases_succ, RationalTube.interpolateBit,
          sub_zero, one_mul, zero_mul, add_zero]
      simpa only [hPoint block] using hBox block i
    · rw [SourcePatchedGlobalField.phaseField, if_neg hOverride] at hActive
      exact FeatureSupport.active_route_mem_search E.predecessor E.successor u v hEdge phase x H h
        hH hPositive hRadius hPiece hActive
  apply List.mem_filter.mpr
  refine ⟨hSearch, ?_⟩
  simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq] using And.intro hPiece hActive

/-- The actual selected upper value equals every semantic nondefault
retained piece in its actual wedge, without a local-cover or selection
oracle premise. This is the common-value property for global gluing. -/
theorem upperField_eq_active_piece {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hPiece : FeatureSupport.inPiece E.predecessor E.successor u v phase x H)
    (hActive : SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N) :
    SourcePatchedGlobalField.upperField E x H h = SourcePatchedGlobalField.phaseField E u v phase x H h := by
  have hMember := phaseField_active_found E u v hEdge phase x H h hHeight hPositive hGap hRadius hPiece hActive
  cases hList : SourcePatchedGlobalField.activeRoutes E x H h with
  | nil => simp [hList] at hMember
  | cons route rest =>
      rcases route with ⟨⟨u', v'⟩, phase'⟩
      have hSelected : ((u', v'), phase') ∈ SourcePatchedGlobalField.activeRoutes E x H h := by simp [hList]
      rw [SourcePatchedGlobalField.upperField, hList]
      exact SourcePieceCompatibility.all_active_pieces_agree E x u' v' u v phase' phase H h
        hPositive hGap hWidth hRadius hLocalWidth hSelected hMember

end SourceFeatureSupport
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
