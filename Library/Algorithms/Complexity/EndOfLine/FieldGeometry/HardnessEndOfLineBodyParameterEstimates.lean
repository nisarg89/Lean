import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineActivePieceCompatibility
import Mathlib.Tactic

/-!
# Body-only parameter estimates and isolated source overrides

A horizontal route parameter ignores height exactly. Resetting height to
3/4 lifts a body box to a full box without changing that parameter. This
strengthens the source-override separation: any successful route near a
source-first start query is that same route, even if the other route value
is the default. This is needed when removing the nondefault optimization
from the mathematical finite affine selector model.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace BodyParameterEstimates

/-- Reset only the extra height coordinate, preserving every body bit. -/
def resetHeight {N : ℕ} (x : Fin (3 * N + 1) → ℚ) : Fin (3 * N + 1) → ℚ :=
  Fin.cases (3 / 4) (fun j => x j.succ)

theorem parameter_resetHeight {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) :
    RoutedPhaseField.parameter u v phase (resetHeight x) = RoutedPhaseField.parameter u v phase x := by
  unfold RoutedPhaseField.parameter OrthogonalProjection.lineParameter
  change ThreeShellField.dot (SegmentField.tangent u v phase)
      (OrthogonalProjection.difference (SegmentField.start u v phase) (resetHeight x)) /
      ThreeShellField.squareNorm (SegmentField.tangent u v phase) =
    ThreeShellField.dot (SegmentField.tangent u v phase)
      (OrthogonalProjection.difference (SegmentField.start u v phase) x) /
      ThreeShellField.squareNorm (SegmentField.tangent u v phase)
  congr 1
  simp [ThreeShellField.dot, Fin.sum_univ_succ, resetHeight, OrthogonalProjection.difference]

theorem body_resetHeight {N : ℕ} (x : Fin (3 * N + 1) → ℚ) :
    EndpointCaps.body (resetHeight x) = EndpointCaps.body x := by
  funext block i
  simp [EndpointCaps.body, SegmentField.coordinateIndex, resetHeight]

/-- A body-only finish box suffices for the same dimension-free 2r bound. -/
theorem parameter_finish_body_box {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hBody : ∀ block i, |EndpointCaps.body x block i -
      SegmentField.finish u v phase (SegmentField.coordinateIndex (some (block, i)))| ≤ r) :
    |RoutedPhaseField.parameter u v phase x - 1| ≤ 2 * r := by
  have hBox : ∀ index, |resetHeight x index - SegmentField.finish u v phase index| ≤ r := by
    intro index
    refine Fin.cases ?_ (fun j => ?_) index
    · simpa [resetHeight] using hr
    · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
      have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ :=
        congrArg Fin.succ (finProdFinEquiv.apply_symm_apply j)
      simpa only [EndpointCaps.body, hIndex, resetHeight, Fin.cases_succ] using hBody coordinate.1 coordinate.2
  have h := ParameterEstimates.parameter_finish_box u v hne phase (resetHeight x) r hBox
  simpa only [parameter_resetHeight] using h

/-- A source-first start query cannot have any distinct successful nearby
route, even one whose local routine is already the default. -/
theorem source_override_unique_search {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v u' v' : Fin N → Bool) (phase' : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hStart : RoutedPhaseField.parameter E.source v .first x < H)
    (hSearch : ((E.source, v), Phase.first) ∈ FiniteLocalRoutes.search E.predecessor E.successor
      (EndpointCaps.body x) (FeatureSupport.radius H h))
    (hSearch' : ((u', v'), phase') ∈ FiniteLocalRoutes.search E.predecessor E.successor
      (EndpointCaps.body x) (FeatureSupport.radius H h)) :
    ((E.source, v), Phase.first) = ((u', v'), phase') := by
  obtain ⟨_, hEdge, t, _, _, hTube⟩ :=
    (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) E.source v .first _).mp hSearch
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ :=
    (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u' v' phase' _).mp hSearch'
  rcases LocalRouteAdjacency.equal_or_neighbors E.predecessor E.successor (EndpointCaps.body x)
      E.source v u' v' .first phase' _ hRadius hSearch hSearch' with hSame | hForward | hBackward
  · exact hSame
  · simp only [PhaseAdjacency.next, Option.some.injEq] at hForward
    cases hForward
    have hBody := ActivePieceCompatibility.neighbor_common_body_box E.predecessor E.successor E.source v .first
      ((E.source, v), .middle) rfl x _ t t' hTube hTube'
    have hr : 0 ≤ FeatureSupport.radius H h := by dsimp [FeatureSupport.radius]; linarith
    have hNear := parameter_finish_body_box E.source v hEdge.2.2 .first x _ hr hBody
    rw [abs_le] at hNear
    exact False.elim (by linarith)
  · have hPrevious := NeighborFieldGluing.previous_of_next E.predecessor E.successor u' v' hEdge'
      phase' ((E.source, v), .first) hBackward
    have hNoIn := RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred
    simp [PhaseAdjacency.previous, hNoIn] at hPrevious

end BodyParameterEstimates
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
