import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineRobustPieceNeighborhoods
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalPatternBound
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourceFeatureSupport
import Mathlib.Tactic

/-!
# Stable valid-route coverage at every nondefault upper-field query

The ordinary corner-boundary replacement supplies a robust previous or
next route. The source corner instead has zero vertical contribution in
all body coordinates and the actual source has no predecessor wedge.
Together these give a genuine positive-radius valid-route cover wherever
the selected upper field is nondefault.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace StableActiveCover

open ThreeShellField AffineNeighborhoods RobustPieceNeighborhoods

/-- Strict body support of the actual vertical-to-horizontal source corner. -/
theorem source_corner_body_lt {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H)
    (hOut : 0 < RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) x H)
    (hActive : EntranceField.corner source target x H h ≠ SegmentField.defaultVector N) :
    ∀ block i, |EndpointCaps.body x block i - RationalTube.bit (source i)| < FeatureSupport.radius H h := by
  let vertex := EntranceField.finish source
  let incoming := EntranceField.tangent N
  let outgoing := SegmentField.tangent source target .first
  let a := RationalCornerCut.alpha vertex incoming outgoing x H
  let normal := RationalCornerCut.normal vertex incoming outgoing x H
  have hAlpha := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hIn hOut.le (by linarith)
  have ha : 0 ≤ a ∧ a ≤ 1 := hAlpha
  have hNormal := SourceFeatureSupport.source_corner_active_normal source target x H h hPositive hActive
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
    have hWeight : 0 ≤ H * (1 - a) := mul_nonneg hH (sub_nonneg.mpr ha.2)
    rw [hIdentity, abs_mul, abs_of_nonneg hWeight]
    have hBound : H * (1 - a) * |outgoing index| ≤ H * (1 - a) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (PhaseCornerField.tangent_coordinate_bound source target .first index) hWeight
    have hHA : 0 ≤ H * a := mul_nonneg hH ha.1
    nlinarith
  have hN := StrictTubeSupport.normal_coordinate_lt normal h hPositive hNormal index
  have hIdentity : EndpointCaps.body x block i - RationalTube.bit (source i) =
      (RationalCornerCut.cutPoint vertex incoming outgoing x H index - vertex index) - normal index := by
    rw [← hVertex]
    dsimp [normal, RationalCornerCut.normal, OrthogonalProjection.difference, EndpointCaps.body, index]
    ring
  rw [hIdentity]
  have hAbs := abs_sub (RationalCornerCut.cutPoint vertex incoming outgoing x H index - vertex index) (normal index)
  dsimp [FeatureSupport.radius]
  linarith

/-- A nondefault actual source override itself has stable valid membership;
its absent graph predecessor imposes no unstable artificial wedge. -/
theorem source_override_valid_stable {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor E.source v)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hStart : RoutedPhaseField.parameter E.source v .first x < H)
    (hActive : EntranceField.corner E.source v x H h ≠ SegmentField.defaultVector N) :
    Stable (fun y => ((E.source, v), Phase.first) ∈ AffineSelectorModel.globalValid E y H h) x := by
  have hH : 0 < H := by linarith
  have hIn := SourcePatchedGlobalField.vertical_offset_nonnegative E.source x H hHeight
  have hOut : 0 < RationalCornerCut.outgoingOffset (EntranceField.finish E.source)
      (SegmentField.tangent E.source v .first) x H := by
    have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by simp [EntranceField.finish]
    rw [hVertex]
    change 0 < H - RoutedPhaseField.parameter E.source v .first x
    linarith
  have hStrict := source_corner_body_lt E.source v x H h hH.le hPositive hIn hOut hActive
  have hPoint (block : Fin 3) (i : Fin N) :
      RationalTube.point E.source v .first 0 block i = RationalTube.bit (E.source i) := by
    rw [← PhaseAdjacency.point_coordinate E.source v .first 0 block i]
    simp [OrthogonalProjection.point, PhaseAdjacency.vertex, SourceCollar.entrance]
  have hFits := StrictTubeSupport.fits_stable_of_strict_tube E.source v .first x (FeatureSupport.radius H h) 0
    (by norm_num) (by norm_num) (by
      intro block i
      rw [hPoint]
      exact hStrict block i)
  have hNoIn := RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred
  have hRobust : Robust E.predecessor E.successor E.source v .first x H := by
    constructor
    · intro _
      simp [startPositive, PhaseAdjacency.previous, hNoIn]
    · intro h
      exact False.elim (by linarith)
  have hPiece := inPiece_stable E.predecessor E.successor E.source v .first x H hRobust
  exact (hFits.and hPiece).mono (by
    intro y hy
    classical
    simp [AffineSelectorModel.globalValid, hEdge, hy.1, hy.2])

/-- Every nondefault semantic patched piece has some retained route that
stays valid on an entire ball. At an ordinary wedge boundary the route can
be the neighboring phase, exactly as in the manuscript's path geometry. -/
theorem patched_active_cover {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hPiece : FeatureSupport.inPiece E.predecessor E.successor u v phase x H)
    (hActive : SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N) :
    Stable (fun y => AffineSelectorModel.globalValid E y H h ≠ []) x := by
  by_cases hOverride : u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase x < H
  · rcases hOverride with ⟨rfl, rfl, hStart⟩
    rw [SourcePatchedGlobalField.phaseField, if_pos ⟨rfl, rfl, hStart⟩] at hActive
    exact (source_override_valid_stable E v hEdge x H h hHeight hPositive hGap hWidth hStart hActive).mono (by
      intro y hy hEmpty
      simpa [hEmpty] using hy)
  · rw [SourcePatchedGlobalField.phaseField, if_neg hOverride] at hActive
    obtain ⟨route, hEdge', hRobust, hAgree, _⟩ := active_robust_chart E.predecessor E.successor
      u v hEdge phase x H h hPositive hGap hWidth hPiece hActive
    have hActive' : RoutedPhaseField.field E.predecessor E.successor route.1.1 route.1.2 route.2 x H h ≠
        SegmentField.defaultVector N := by rw [hAgree]; exact hActive
    exact (robust_active_valid_stable E route.1.1 route.1.2 hEdge' route.2 x H h
      hPositive hGap hWidth.le hRobust hActive').mono (by
      intro y hy hEmpty
      simpa [hEmpty] using hy)

/-- A literal nondefault upper-selector value has a nonempty valid list
throughout one positive rational neighborhood; no cover premise remains. -/
theorem upper_nondefault_cover {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hActive : SourcePatchedGlobalField.upperField E x H h ≠ SegmentField.defaultVector N) :
    Stable (fun y => AffineSelectorModel.globalValid E y H h ≠ []) x := by
  cases hList : SourcePatchedGlobalField.activeRoutes E x H h with
  | nil => exact False.elim (hActive (by simp [SourcePatchedGlobalField.upperField, hList]))
  | cons route rest =>
      have hMem : route ∈ SourcePatchedGlobalField.activeRoutes E x H h := by simp [hList]
      have hSearch := (List.mem_filter.mp hMem).1
      obtain ⟨_, hEdge, _, _, _, _⟩ := (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x)
        route.1.1 route.1.2 route.2 _).mp hSearch
      have hPair : FeatureSupport.inPiece E.predecessor E.successor route.1.1 route.1.2 route.2 x H ∧
          SourcePatchedGlobalField.phaseField E route.1.1 route.1.2 route.2 x H h ≠ SegmentField.defaultVector N := by
        simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq] using (List.mem_filter.mp hMem).2
      exact patched_active_cover E route.1.1 route.1.2 hEdge route.2 x H h hHeight
        hPositive hGap hWidth hPair.1 hPair.2

end StableActiveCover
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
