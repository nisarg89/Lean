import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineEntranceCutGluing
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineActivePieceCompatibility
import Mathlib.Tactic

/-!
# Complete source-override compatibility of the upper global selector

The distinguished source has no predecessor phase. Its overridden first
phase cannot overlap any distinct active piece: the only possible next
piece is its own middle phase, whose active height and common bend box
would force the first phase parameter near one, contradicting its source
start branch. All remaining pairs reduce to the already proved ordinary
compatibility theorem. The source outgoing-cut identity is also proved on
the whole upper-half interface, including the zero-denominator cut-plane
intersection.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SourcePieceCompatibility

open ThreeShellField

/-- An active source override and another active record can only be the
same route. The absent predecessor and actual middle-phase geometry rule
out both possible neighboring alternatives. -/
theorem source_override_forces_same_route {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v u' v' : Fin N → Bool) (phase' : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hStart : RoutedPhaseField.parameter E.source v .first x < H)
    (hMem : ((E.source, v), Phase.first) ∈ SourcePatchedGlobalField.activeRoutes E x H h)
    (hMem' : ((u', v'), phase') ∈ SourcePatchedGlobalField.activeRoutes E x H h) :
    ((E.source, v), Phase.first) = ((u', v'), phase') := by
  have hSearch := (List.mem_filter.mp hMem).1
  have hSearch' := (List.mem_filter.mp hMem').1
  obtain ⟨_, hEdge, t, _, _, hTube⟩ :=
    (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) E.source v .first _).mp hSearch
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ :=
    (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u' v' phase' _).mp hSearch'
  rcases LocalRouteAdjacency.equal_or_neighbors E.predecessor E.successor (EndpointCaps.body x)
      E.source v u' v' .first phase' _ hRadius hSearch hSearch' with hSame | hForward | hBackward
  · exact hSame
  · simp only [PhaseAdjacency.next, Option.some.injEq] at hForward
    cases hForward
    have hActiveBool := (List.mem_filter.mp hMem').2
    have hActive : RoutedPhaseField.field E.predecessor E.successor E.source v .middle x H h ≠
        SegmentField.defaultVector N := by
      have hPair : FeatureSupport.inPiece E.predecessor E.successor E.source v .middle x H ∧
          SourcePatchedGlobalField.phaseField E E.source v .middle x H h ≠ SegmentField.defaultVector N := by
        simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq] using hActiveBool
      simpa [SourcePatchedGlobalField.phaseField] using hPair.2
    have hHeight := ActivePieceCompatibility.active_height E.predecessor E.successor E.source v .middle x H h hPositive hActive
    have hWide : 3 * h ≤ FeatureSupport.radius H h := by
      dsimp [FeatureSupport.radius]
      linarith
    have hBox := ActivePieceCompatibility.neighbor_common_box_of_height E.predecessor E.successor
      E.source v .first ((E.source, v), .middle) rfl x _ t t' hTube hTube' (hHeight.le.trans hWide)
    have hParameter := ParameterEstimates.parameter_finish_box E.source v hEdge.2.2 .first x _ hBox
    rw [abs_le] at hParameter
    exact False.elim (by linarith)
  · have hPrevious := NeighborFieldGluing.previous_of_next E.predecessor E.successor u' v' hEdge'
      phase' ((E.source, v), .first) hBackward
    have hNoIn := RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred
    simp [PhaseAdjacency.previous, hNoIn] at hPrevious

/-- All active upper records have exactly the same value, including the
actual distinguished-source vertical corner. Thus the global upper value
is independent of first-entry ordering and pointer-query enumeration. -/
theorem all_active_pieces_agree {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hMem : ((u, v), phase) ∈ SourcePatchedGlobalField.activeRoutes E x H h)
    (hMem' : ((u', v'), phase') ∈ SourcePatchedGlobalField.activeRoutes E x H h) :
    SourcePatchedGlobalField.phaseField E u v phase x H h =
      SourcePatchedGlobalField.phaseField E u' v' phase' x H h := by
  by_cases hOverride : u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase x < H
  · rcases hOverride with ⟨rfl, rfl, hStart⟩
    have hSame := source_override_forces_same_route E v u' v' phase' x H h
      hPositive hGap hRadius hLocalWidth hStart hMem hMem'
    cases hSame
    rfl
  · by_cases hOverride' : u' = E.source ∧ phase' = .first ∧ RoutedPhaseField.parameter u' v' phase' x < H
    · rcases hOverride' with ⟨rfl, rfl, hStart'⟩
      have hSame := source_override_forces_same_route E v' u v phase x H h
        hPositive hGap hRadius hLocalWidth hStart' hMem' hMem
      cases hSame
      rfl
    · have hSearch := (List.mem_filter.mp hMem).1
      have hSearch' := (List.mem_filter.mp hMem').1
      have hPair : FeatureSupport.inPiece E.predecessor E.successor u v phase x H ∧
          RoutedPhaseField.field E.predecessor E.successor u v phase x H h ≠ SegmentField.defaultVector N := by
        have hBool := (List.mem_filter.mp hMem).2
        simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq,
          SourcePatchedGlobalField.phaseField, if_neg hOverride] using hBool
      have hPair' : FeatureSupport.inPiece E.predecessor E.successor u' v' phase' x H ∧
          RoutedPhaseField.field E.predecessor E.successor u' v' phase' x H h ≠ SegmentField.defaultVector N := by
        have hBool := (List.mem_filter.mp hMem').2
        simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq,
          SourcePatchedGlobalField.phaseField, if_neg hOverride'] using hBool
      have hOldMem := (GlobalFieldCandidate.mem_activeRoutes_iff E.predecessor E.successor x u v phase H h).mpr
        ⟨hSearch, hPair.1, hPair.2⟩
      have hOldMem' := (GlobalFieldCandidate.mem_activeRoutes_iff E.predecessor E.successor x u' v' phase' H h).mpr
        ⟨hSearch', hPair'.1, hPair'.2⟩
      rw [SourcePatchedGlobalField.phaseField, if_neg hOverride,
        SourcePatchedGlobalField.phaseField, if_neg hOverride']
      exact ActivePieceCompatibility.all_active_pieces_agree E.predecessor E.successor x u v u' v' phase phase'
        H h hPositive hGap hWidth hRadius hLocalWidth hOldMem hOldMem'

/-- At the source outgoing cut plane, the entire corner agrees with the
ordinary first-phase routine throughout the upper half. A zero vertical
offset lies on the already-proved incoming-height cut, where both are
exactly the default; no positivity exception remains. -/
theorem source_outgoing_cut_eq_ordinary {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hParameter : RoutedPhaseField.parameter E.source v .first x = H) :
    EntranceField.corner E.source v x H h = RoutedPhaseField.field E.predecessor E.successor E.source v .first x H h := by
  have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by simp [EntranceField.finish]
  have hOut : RationalCornerCut.outgoingOffset (EntranceField.finish E.source)
      (SegmentField.tangent E.source v .first) x H = 0 := by
    rw [hVertex]
    change H - RoutedPhaseField.parameter E.source v .first x = 0
    rw [hParameter, sub_self]
  have hInNonnegative := SourcePatchedGlobalField.vertical_offset_nonnegative E.source x H hHeight
  by_cases hInPositive : 0 < RationalCornerCut.incomingOffset (EntranceField.finish E.source) (EntranceField.tangent N) x H
  · rw [EntranceField.corner_outgoing_interface E.source v x H h hOut hInPositive]
    have hNotStart : ¬ RoutedPhaseField.parameter E.source v .first x < H := by simp [hParameter]
    have hNotFinish : ¬ 1 - H < RoutedPhaseField.parameter E.source v .first x := by rw [hParameter]; linarith
    simp [RoutedPhaseField.field, hNotStart, hNotFinish]
  · have hInZero : RationalCornerCut.incomingOffset (EntranceField.finish E.source) (EntranceField.tangent N) x H = 0 := by linarith
    have hCut : x 0 = SourcePatchedGlobalField.entranceCut H := by
      rw [RationalCornerCut.incomingOffset, SourcePatchedGlobalField.vertical_relativeParameter] at hInZero
      dsimp [SourcePatchedGlobalField.entranceCut]
      linarith
    rw [EntranceCutGluing.ordinary_default_at_cut E.predecessor E.successor E.source v .first x H h hPositive hGap hCut]
    unfold EntranceField.corner RationalCornerGuard.field
    rw [hInZero, hOut, zero_add]
    norm_num

end SourcePieceCompatibility
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
