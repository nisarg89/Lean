import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineEntranceBoundaryPatch
import Mathlib.Tactic

/-!
# A literal global field with the distinguished-source cap removed

Below the actual vertical incoming cut plane, use the nonvanishing inward
boundary entrance. Above it, the distinguished source's first-phase start
routine is replaced by its actual vertical-to-horizontal corner. Every
other phase uses the original pointer-computed corner/cap routine. A fixed
six-route search selects a nondefault local piece, returning the constant
default when no piece is active. Every approximate zero of this completely
specified global rational field now decodes a genuine noninitial EOL
solution; the earlier source exception has been removed.

The separate remaining global obligations are overlap compatibility,
quantitative Lipschitz bounds and finite source-circuit realization.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SourcePatchedGlobalField

open ThreeShellField

/-- Actual height of the incoming vertical cut, not an extra feature
parameter or a caller-supplied location. -/
def entranceCut (H : ℚ) : ℚ := (3 / 4) * (1 - H)

theorem vertical_relativeParameter {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) :
    RationalCornerCut.relativeParameter (EntranceField.finish source) (EntranceField.tangent N) x =
      (4 / 3) * x 0 - 1 := by
  simp [RationalCornerCut.relativeParameter, dot, EntranceField.tangent,
    EntranceField.finish, PhaseAdjacency.vertex, SegmentField.flatten,
    SourceCollar.entrance, OrthogonalProjection.difference, Fin.sum_univ_succ]
  ring

/-- Above the selected incoming cut plane the literal vertical offset is
nonnegative, so the source corner lies in its actual wedge. -/
theorem vertical_offset_nonnegative {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (H : ℚ) (hHeight : entranceCut H ≤ x 0) :
    0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H := by
  rw [RationalCornerCut.incomingOffset, vertical_relativeParameter]
  dsimp [entranceCut] at hHeight
  linarith

/-- Only the known source's first-phase start is replaced; all other
local routines are the actual already-defined endpoint/corner formulas. -/
def phaseField {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  if u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase x < H then
    EntranceField.corner E.source v x H h
  else RoutedPhaseField.field E.predecessor E.successor u v phase x H h

/-- No distinguished-source exception remains in the actual upper-half
local routine: every approximate zero is an existing EOL solution. -/
theorem phaseField_approx_zero_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hHeight : entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |phaseField E u v phase x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  unfold phaseField at hSmall
  split_ifs at hSmall with hSourceStart
  · rcases hSourceStart with ⟨rfl, rfl, hStart⟩
    have hIn := vertical_offset_nonnegative E.source x H hHeight
    have hOut : 0 ≤ RationalCornerCut.outgoingOffset (EntranceField.finish E.source)
        (SegmentField.tangent E.source v .first) x H := by
      have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by
        simp [EntranceField.finish]
      rw [hVertex]
      change 0 ≤ H - RoutedPhaseField.parameter E.source v .first x
      linarith
    exact False.elim (EndpointCaps.not_small_of_lower _ ε hε hAccuracy
      (EntranceField.corner_squareNorm_lower E.source v hEdge.2.2 x H h hPositive hIn hOut) hSmall)
  · rcases RoutedPhaseField.field_approx_zero_endpoint_or_source E u v hEdge phase x H h ε
      hPositive hGap hRadius hε hAccuracy hSmall with hSolution | hSource
    · exact hSolution
    · exact False.elim (hSourceStart hSource)

theorem phaseField_approx_zero_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hHeight : entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |phaseField E u v phase x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  exact (phaseField_approx_zero_endpoint E u v hEdge phase x H h ε hHeight hPositive hGap hRadius hε hAccuracy hSmall).solution

/-- Literal active-piece test in the upper region. -/
def active {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (route : FiniteLocalRoutes.Route N) : Bool :=
  decide (FeatureSupport.inPiece E.predecessor E.successor route.1.1 route.1.2 route.2 x H ∧
    phaseField E route.1.1 route.1.2 route.2 x H h ≠ SegmentField.defaultVector N)

def activeRoutes {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : List (FiniteLocalRoutes.Route N) :=
  (FiniteLocalRoutes.search E.predecessor E.successor (EndpointCaps.body x) (FeatureSupport.radius H h)).filter
    (active E x H h)

theorem activeRoutes_length_le {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : (activeRoutes E x H h).length ≤ 6 :=
  (List.length_filter_le _ _).trans (FiniteLocalRoutes.search_length_le _ _ _ _)

/-- Upper global routine, returning the first actual active candidate. -/
def upperField {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  match activeRoutes E x H h with
  | [] => SegmentField.defaultVector N
  | route :: _ => phaseField E route.1.1 route.1.2 route.2 x H h

/-- Every approximate zero in the actual upper routine yields a genuine
End-of-Line answer, including all target components and all tie cases. -/
theorem upperField_approx_zero_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hHeight : entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |upperField E x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  cases hList : activeRoutes E x H h with
  | nil =>
      simp only [upperField, hList] at hSmall
      apply False.elim (EndpointCaps.not_small_of_lower _ ε hε hAccuracy _ hSmall)
      rw [SegmentField.default_squareNorm]
      norm_num
  | cons route rest =>
      rcases route with ⟨⟨u, v⟩, phase⟩
      have hMember : ((u, v), phase) ∈ activeRoutes E x H h := by simp [hList]
      have hSearch : ((u, v), phase) ∈ FiniteLocalRoutes.search E.predecessor E.successor
          (EndpointCaps.body x) (FeatureSupport.radius H h) := (List.mem_filter.mp hMember).1
      have hEdge := ((FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u v phase _).mp hSearch).2.1
      simp only [upperField, hList] at hSmall
      exact phaseField_approx_zero_endpoint E u v hEdge phase x H h ε hHeight hPositive hGap hRadius hε hAccuracy hSmall

theorem upperField_approx_zero_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hHeight : entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |upperField E x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  exact (upperField_approx_zero_endpoint E x H h ε hHeight hPositive hGap hRadius hε hAccuracy hSmall).solution

/-- The complete deterministic rational global field, with the inward
boundary entrance below its incoming cut and the patched retained graph
above it. Boundary equality and overlap/Lipschitz estimates remain separate
proof obligations; the actual formula has no omitted field oracle. -/
def field {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  if x 0 ≤ entranceCut H then EntranceBoundaryPatch.field E.source x h
  else upperField E x H h

/-- A single explicit coordinate tolerance suffices simultaneously for
all ordinary shell pieces and the inverse-polynomial boundary patch. -/
def squaredGap (N : ℕ) : ℚ := min (1 / 16) (EntranceBoundaryPatch.gap (EntranceBoundaryPatch.heightSpeed N) ^ 2)

theorem squaredGap_positive (N : ℕ) : 0 < squaredGap N := by
  apply lt_min (by norm_num)
  exact sq_pos_of_pos (EntranceBoundaryPatch.gap_positive _ (EntranceBoundaryPatch.heightSpeed_lower N))

/-- Every approximate zero of the literal globally patched field decodes
a genuine solution of the original End-of-Line instance. The known-source
exception of the earlier candidate has been eliminated by actual formulas. -/
theorem approximate_zero_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < squaredGap N)
    (hSmall : ∀ i, |field E x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  unfold field at hSmall
  split_ifs at hSmall with hLower
  · exact False.elim (EntranceBoundaryPatch.field_not_approx_zero E.source x h ε hε
      (hAccuracy.trans_le (min_le_right _ _)) hSmall)
  · exact upperField_approx_zero_endpoint E x H h ε (le_of_lt (lt_of_not_ge hLower))
      hPositive hGap hRadius hε (hAccuracy.trans_le (min_le_left _ _)) hSmall

theorem approximate_zero_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < squaredGap N)
    (hSmall : ∀ i, |field E x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  exact (approximate_zero_endpoint E x H h ε hPositive hGap hRadius hε hAccuracy hSmall).solution

/-- The complete field has a strictly inward height direction on the
bottom cube face, under the actual small-cut-width condition. -/
theorem bottom_inward {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hWidth : H ≤ 1) (hBottom : x 0 = 0) :
    1 / 2 ≤ field E x H h 0 := by
  have hLower : x 0 ≤ entranceCut H := by rw [hBottom]; dsimp [entranceCut]; linarith
  rw [field, if_pos hLower]
  exact EntranceBoundaryPatch.field_bottom_inward E.source x h hBottom

end SourcePatchedGlobalField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
