import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourcePatchedGlobalField
import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerDisplacement
import Mathlib.Tactic

/-!
# Actual inward boundary conditions of the source-patched global field

Every original routed body coordinate lies in [1/4,3/4], so no narrow
route search can succeed on a body face. Those faces therefore see either
the inward radial lower patch or the zero-body constant upper default.
On the top height face every graph/source-corner normal is outside its
last shell, giving the strict negative-height default. Together with the
already strict positive bottom direction this proves the exact inward
predicate used by StrongSpernerDisplacement, for the actual global formula.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace GlobalBoundary

open ThreeShellField

/-- All coordinates of every original rational route segment are
quarter-separated from the body faces. -/
theorem point_in_quarter_cube {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (block : Fin 3) (i : Fin N) :
    1 / 4 ≤ RationalTube.point u v phase t block i ∧
      RationalTube.point u v phase t block i ≤ 3 / 4 := by
  have hbit (b : Bool) : 1/4 ≤ RationalTube.bit b ∧ RationalTube.bit b ≤ 3/4 := by
    cases b <;> norm_num [RationalTube.bit]
  have hlin (a b : Bool) : 1/4 ≤ RationalTube.interpolateBit a b t ∧
      RationalTube.interpolateBit a b t ≤ 3/4 := by
    cases a <;> cases b <;> constructor <;>
      norm_num [RationalTube.interpolateBit,RationalTube.bit] <;> linarith
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) block
  · cases phase
    · exact hbit (u i)
    · exact hbit (u i)
    · exact hlin (u i) (v i)
  · cases phase
    · exact hbit (u i)
    · exact hlin (u i) (v i)
    · exact hbit (v i)
  · cases phase
    · exact hlin (u i) (v i)
    · exact hbit (v i)
    · exact hbit (v i)


/-- A body-face query has no successful route at radius below 1/4,
regardless of pointer consistency or any other query coordinate. -/
theorem search_empty_at_body_face {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (x : Fin (3 * N + 1) → ℚ)
    (r : ℚ) (hr : r < 1 / 4) (block : Fin 3) (i : Fin N)
    (hFace : EndpointCaps.body x block i = 0 ∨ EndpointCaps.body x block i = 1) :
    FiniteLocalRoutes.search P S (EndpointCaps.body x) r = [] := by
  cases hList : FiniteLocalRoutes.search P S (EndpointCaps.body x) r with
  | nil => rfl
  | cons route rest =>
      rcases route with ⟨⟨u, v⟩, phase⟩
      have hMember : ((u, v), phase) ∈ FiniteLocalRoutes.search P S (EndpointCaps.body x) r := by simp [hList]
      obtain ⟨_, _, t, ht0, ht1, hTube⟩ :=
        (FiniteLocalRoutes.mem_search_iff P S (EndpointCaps.body x) u v phase r).mp hMember
      have hPoint := point_in_quarter_cube u v phase t ht0 ht1 block i
      have hClose := hTube block i
      rw [abs_le] at hClose
      rcases hFace with hZero | hOne
      · rw [hZero] at hClose
        exact False.elim (by linarith)
      · rw [hOne] at hClose
        exact False.elim (by linarith)

/-- The upper global field has zero body direction on every body face. -/
theorem upperField_body_face {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (block : Fin 3) (i : Fin N)
    (hFace : EndpointCaps.body x block i = 0 ∨ EndpointCaps.body x block i = 1) :
    SourcePatchedGlobalField.upperField E x H h = SegmentField.defaultVector N := by
  have hEmpty := search_empty_at_body_face E.predecessor E.successor x _ hRadius block i hFace
  simp [SourcePatchedGlobalField.upperField, SourcePatchedGlobalField.activeRoutes, hEmpty]

/-- Actual graph tangents have zero height component. -/
@[simp] theorem graph_tangent_height {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    SegmentField.tangent u v phase 0 = 0 := by
  rw [SegmentField.tangent_eq_flatten]
  rfl

@[simp] theorem graph_start_height {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    SegmentField.start u v phase 0 = 3 / 4 := rfl

@[simp] theorem graph_finish_height {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    SegmentField.finish u v phase 0 = 3 / 4 := rfl

/-- Ordinary line projection preserves the constant graph height. -/
theorem graph_normal_height {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) :
    OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x 0 = 3 / 4 - x 0 := by
  simp [OrthogonalProjection.normal, OrthogonalProjection.projection, OrthogonalProjection.point,
    OrthogonalProjection.difference]

/-- Every horizontal shortcut also stays on the graph's height slice. -/
theorem graph_corner_normal_height {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H : ℚ) (hVertex : vertex 0 = 3 / 4) :
    RationalCornerCut.normal vertex (SegmentField.tangent u v phase)
      (SegmentField.tangent u' v' phase') x H 0 = 3 / 4 - x 0 := by
  simp [RationalCornerCut.normal, RationalCornerCut.cutPoint,
    OrthogonalProjection.difference, hVertex]

/-- One far coordinate suffices to put the exact rational profile in its
constant outer shell. -/
theorem profile_default_of_height_far {D : ℕ} (tangent normal default : Fin D → ℚ)
    (h : ℚ) (hPositive : 0 < h) (index : Fin D) (hFar : 3 * h ≤ |normal index|) :
    profile tangent normal default h = default := by
  apply EndpointCaps.profile_eq_default_of_far tangent normal default h hPositive
  have hCoord := coordinate_square_le normal index
  have hAbs := abs_nonneg (normal index)
  have hSquare := sq_abs (normal index)
  nlinarith

theorem straight_default_of_height_far {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h) (hFar : 3 * h ≤ |3 / 4 - x 0|) :
    PhaseCornerField.straightField u v phase x h = SegmentField.defaultVector N := by
  apply profile_default_of_height_far _ _ _ h hPositive 0
  simpa [graph_normal_height] using hFar

theorem corner_default_of_height_far {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hVertex : vertex 0 = 3 / 4) (hFar : 3 * h ≤ |3 / 4 - x 0|) :
    PhaseCornerField.field vertex u v u' v' phase phase' x H h = SegmentField.defaultVector N := by
  unfold PhaseCornerField.field RationalCornerGuard.field
  split_ifs
  · apply profile_default_of_height_far _ _ _ h hPositive 0
    simpa [graph_corner_normal_height vertex u v u' v' phase phase' x H hVertex] using hFar
  · rfl

/-- Both endpoint caps and all actual phase corners have reverted to the
same default whenever the height is outside the graph's final shell. -/
theorem ordinary_field_default_of_height_far {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hFar : 3 * h ≤ |3 / 4 - x 0|) :
    RoutedPhaseField.field P S u v phase x H h = SegmentField.defaultVector N := by
  have hStraight := straight_default_of_height_far u v phase x h hPositive hFar
  have hStart : RoutedPhaseField.startRoutine P S u v phase x H h = SegmentField.defaultVector N := by
    cases hPrevious : PhaseAdjacency.previous P S u v phase with
    | none =>
        rw [RoutedPhaseField.startRoutine, hPrevious]
        unfold EndpointCaps.startField
        rw [hStraight, EndpointCaps.taper_same]
    | some route =>
        rw [RoutedPhaseField.startRoutine, hPrevious]
        exact corner_default_of_height_far _ route.1.1 route.1.2 u v route.2 phase x H h hPositive rfl hFar
  have hFinish : RoutedPhaseField.finishRoutine P S u v phase x H h = SegmentField.defaultVector N := by
    cases hNext : PhaseAdjacency.next P S u v phase with
    | none =>
        rw [RoutedPhaseField.finishRoutine, hNext]
        unfold EndpointCaps.finishField
        rw [hStraight, EndpointCaps.taper_same]
    | some route =>
        rw [RoutedPhaseField.finishRoutine, hNext]
        exact corner_default_of_height_far _ u v route.1.1 route.1.2 phase route.2 x H h hPositive rfl hFar
  dsimp only [RoutedPhaseField.field]
  split_ifs <;> assumption

/-- A source shortcut with nonnegative wedge offsets never rises above
its common source vertex. On the top face it is therefore outside its
last shell, exactly like the graph pieces. -/
theorem source_corner_top_default {N : ℕ} (source target : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hShell : 3 * h ≤ 1 / 4) (hTop : x 0 = 1)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) x H) :
    EntranceField.corner source target x H h = SegmentField.defaultVector N := by
  unfold EntranceField.corner RationalCornerGuard.field
  split_ifs with hDen
  · have hA := RationalCornerCut.alpha_bounds (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) x H hIn hOut hDen
    have hHeight : RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
        (SegmentField.tangent source target .first) x H 0 ≤ -1 / 4 := by
      simp only [RationalCornerCut.normal, OrthogonalProjection.difference, RationalCornerCut.cutPoint,
        graph_tangent_height, mul_zero, add_zero, EntranceField.tangent, Fin.cases_zero,
        EntranceField.finish, PhaseAdjacency.vertex, SegmentField.flatten, SourceCollar.entrance, hTop]
      have hp : 0 ≤ H * RationalCornerCut.alpha (EntranceField.finish source) (EntranceField.tangent N)
          (SegmentField.tangent source target .first) x H := mul_nonneg hH hA.1
      simp only [EntranceField.finish, PhaseAdjacency.vertex] at hp
      nlinarith
    apply profile_default_of_height_far _ _ _ h hPositive 0
    have hAbs := neg_le_abs (RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) x H 0)
    linarith
  · rfl

/-- Every patched phase, without selecting a route, equals the exact
default at the top face. -/
theorem phaseField_top_default {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hH : 0 ≤ H) (hPositive : 0 < h) (hShell : 3 * h ≤ 1 / 4) (hTop : x 0 = 1) :
    SourcePatchedGlobalField.phaseField E u v phase x H h = SegmentField.defaultVector N := by
  unfold SourcePatchedGlobalField.phaseField
  split_ifs with hSourceStart
  · rcases hSourceStart with ⟨rfl, rfl, hStart⟩
    apply source_corner_top_default E.source v x H h hH hPositive hShell hTop
    · apply SourcePatchedGlobalField.vertical_offset_nonnegative
      rw [hTop]
      dsimp [SourcePatchedGlobalField.entranceCut]
      linarith
    · have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by
        simp [EntranceField.finish]
      rw [hVertex]
      change 0 ≤ H - RoutedPhaseField.parameter E.source v .first x
      linarith
  · apply ordinary_field_default_of_height_far _ _ u v phase x H h hPositive
    rw [hTop]
    norm_num
    exact hShell

/-- The literal active list is empty on the top face, because every
computed candidate is already the default. -/
theorem upperField_top_default {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hShell : 3 * h ≤ 1 / 4) (hTop : x 0 = 1) :
    SourcePatchedGlobalField.upperField E x H h = SegmentField.defaultVector N := by
  have hEmpty : SourcePatchedGlobalField.activeRoutes E x H h = [] := by
    cases hList : SourcePatchedGlobalField.activeRoutes E x H h with
    | nil => rfl
    | cons route rest =>
        rcases route with ⟨⟨u, v⟩, phase⟩
        have hMem : ((u, v), phase) ∈ SourcePatchedGlobalField.activeRoutes E x H h := by simp [hList]
        have hActive := (List.mem_filter.mp hMem).2
        have hPair : FeatureSupport.inPiece E.predecessor E.successor u v phase x H ∧
            SourcePatchedGlobalField.phaseField E u v phase x H h ≠ SegmentField.defaultVector N := by
          simpa only [SourcePatchedGlobalField.active, decide_eq_true_eq] using hActive
        exact False.elim (hPair.2 (phaseField_top_default E u v phase x H h hH hPositive hShell hTop))
  simp [SourcePatchedGlobalField.upperField, hEmpty]

/-- Strict inward height on the upper cube face of the actual complete
lower/upper global routine. -/
theorem top_inward {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hShell : 3 * h ≤ 1 / 4) (hTop : x 0 = 1) :
    SourcePatchedGlobalField.field E x H h 0 = -1 / 2 := by
  have hNotLower : ¬ x 0 ≤ SourcePatchedGlobalField.entranceCut H := by
    rw [hTop]
    dsimp [SourcePatchedGlobalField.entranceCut]
    linarith
  rw [SourcePatchedGlobalField.field, if_neg hNotLower,
    upperField_top_default E x H h hH hPositive hShell hTop]
  rfl

/-- The actual complete global field is inward at every body-coordinate
lower face. No continuity or oracle premise is used here. -/
theorem body_zero_inward {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (block : Fin 3) (i : Fin N)
    (hZero : EndpointCaps.body x block i = 0) :
    0 ≤ SourcePatchedGlobalField.field E x H h (SegmentField.coordinateIndex (some (block, i))) := by
  unfold SourcePatchedGlobalField.field
  split_ifs
  · exact EntranceBoundaryPatch.field_body_zero_inward E.source x h hPositive block i hZero
  · rw [upperField_body_face E x H h hRadius block i (Or.inl hZero)]
    simp [SegmentField.defaultVector, SegmentField.coordinateIndex]

theorem body_one_inward {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (block : Fin 3) (i : Fin N)
    (hOne : EndpointCaps.body x block i = 1) :
    SourcePatchedGlobalField.field E x H h (SegmentField.coordinateIndex (some (block, i))) ≤ 0 := by
  unfold SourcePatchedGlobalField.field
  split_ifs
  · exact EntranceBoundaryPatch.field_body_one_inward E.source x h hPositive block i hOne
  · rw [upperField_body_face E x H h hRadius block i (Or.inr hOne)]
    simp [SegmentField.defaultVector, SegmentField.coordinateIndex]

/-- Exact boundary predicate required by the previously written
StrongSperner mesh-to-approximate-zero theorem, for the actual global field. -/
theorem inwardOnCube {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (H h : ℚ) (hH : 0 ≤ H) (hWidth : H ≤ 1) (hPositive : 0 < h)
    (hShell : 3 * h ≤ 1 / 4) (hRadius : FeatureSupport.radius H h < 1 / 4) :
    StrongSpernerDisplacement.InwardOnCube (fun x => SourcePatchedGlobalField.field E x H h) := by
  constructor
  · intro x _ index
    refine Fin.cases ?_ (fun j => ?_) index
    · intro hZero
      exact (by norm_num : (0 : ℚ) ≤ 1 / 2).trans
        (SourcePatchedGlobalField.bottom_inward E x H h hWidth hZero)
    · intro hZero
      let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
      have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ := by
        change (finProdFinEquiv _).succ = j.succ
        rw [show finProdFinEquiv coordinate = j from finProdFinEquiv.apply_symm_apply j]
      have hBody : EndpointCaps.body x coordinate.1 coordinate.2 = 0 := by
        simpa only [EndpointCaps.body, hIndex] using hZero
      simpa only [hIndex] using body_zero_inward E x H h hPositive hRadius coordinate.1 coordinate.2 hBody
  · intro x _ index
    refine Fin.cases ?_ (fun j => ?_) index
    · intro hOne
      change SourcePatchedGlobalField.field E x H h 0 ≤ 0
      rw [top_inward E x H h hH hPositive hShell hOne]
      norm_num
    · intro hOne
      let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
      have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ := by
        change (finProdFinEquiv _).succ = j.succ
        rw [show finProdFinEquiv coordinate = j from finProdFinEquiv.apply_symm_apply j]
      have hBody : EndpointCaps.body x coordinate.1 coordinate.2 = 1 := by
        simpa only [EndpointCaps.body, hIndex] using hOne
      simpa only [hIndex] using body_one_inward E x H h hPositive hRadius coordinate.1 coordinate.2 hBody

end GlobalBoundary
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
