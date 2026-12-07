import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineClosedRouteRegions
import Mathlib.Tactic

/-!
# Nondefault phase pieces lie strictly inside the route lookup tube

The outer shell is already exactly the default at squared radius 9h².
Every nondefault normal therefore has each coordinate strictly below 3h.
Combining this strict inequality with the shortcut's H/2 bound gives a
strict witness for the unchanged lookup radius H/2+3h. Consequently the
tube part of every active candidate is stable on a positive rational ball.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace StrictTubeSupport

open ThreeShellField AffineNeighborhoods

/-- A strict shell bound gives a strict coordinate bound without roots. -/
theorem normal_coordinate_lt {D : ℕ} (normal : Fin D → ℚ) (h : ℚ)
    (hPositive : 0 < h) (hNormal : squareNorm normal < 9 * h ^ 2) (i : Fin D) :
    |normal i| < 3 * h := by
  have hi := coordinate_square_le normal i
  have hAbs := abs_nonneg (normal i)
  have hSquare := sq_abs (normal i)
  nlinarith

/-- The corner's shortcut displacement is weakly H/2, but its normal is
strictly 3h, so the total box bound is strict. -/
theorem corner_box_lt {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hIn : 0 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H)
    (hOut : 0 ≤ RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hDen : 0 < RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H +
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hActive : PhaseCornerField.field vertex u v u' v' phase phase' x H h ≠ SegmentField.defaultVector N) :
    ∀ i, |x i - vertex i| < FeatureSupport.radius H h := by
  have hNormal := FeatureSupport.corner_nondefault_normal vertex u v u' v' phase phase' x H h hPositive hActive
  intro i
  have hCut := FeatureSupport.cutPoint_coordinate_bound vertex (SegmentField.tangent u v phase)
    (SegmentField.tangent u' v' phase') x H hH hIn hOut hDen
    (PhaseCornerField.tangent_coordinate_bound u v phase)
    (PhaseCornerField.tangent_coordinate_bound u' v' phase') i
  have hN := normal_coordinate_lt _ h hPositive hNormal i
  have hIdentity : x i - vertex i =
      (RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i - vertex i) -
        RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i := by
    dsimp [RationalCornerCut.normal, OrthogonalProjection.difference]
    ring
  rw [hIdentity]
  have h := abs_sub
    (RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i - vertex i)
    (RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i)
  dsimp [FeatureSupport.radius]
  linarith

/-- The cap's straight normal is strictly within the final shell. -/
theorem cap_box_lt {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h offset : ℚ) (hH : 0 ≤ H) (hPositive : 0 < h)
    (hOffset : |RoutedPhaseField.parameter u v phase x - offset| ≤ H)
    (hNormal : squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) < 9 * h ^ 2) :
    ∀ i, |x i - OrthogonalProjection.point (SegmentField.start u v phase) (SegmentField.finish u v phase) offset i| <
      FeatureSupport.radius H h := by
  intro i
  let normal := OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x
  have hIdentity : x i - OrthogonalProjection.point (SegmentField.start u v phase) (SegmentField.finish u v phase) offset i =
      (RoutedPhaseField.parameter u v phase x - offset) * SegmentField.tangent u v phase i - normal i := by
    dsimp [normal, RoutedPhaseField.parameter, SegmentField.tangent, OrthogonalProjection.normal,
      OrthogonalProjection.projection, OrthogonalProjection.point, OrthogonalProjection.difference]
    ring
  have hProduct := mul_le_mul hOffset (PhaseCornerField.tangent_coordinate_bound u v phase i) (abs_nonneg _) hH
  have hN := normal_coordinate_lt normal h hPositive hNormal i
  rw [hIdentity]
  have hAbs := abs_sub ((RoutedPhaseField.parameter u v phase x - offset) * SegmentField.tangent u v phase i) (normal i)
  rw [abs_mul] at hAbs
  dsimp [FeatureSupport.radius]
  linarith

/-- Strict body-tube witnesses for every ordinary nondefault in-piece
phase, including start/finish caps and exact longitudinal cut ties. -/
theorem ordinary_strict_tube {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 < H) (hPositive : 0 < h) (hWidth : 2 * H ≤ 1)
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ block i,
      |EndpointCaps.body x block i - RationalTube.point u v phase t block i| < FeatureSupport.radius H h := by
  by_cases hStart : RoutedPhaseField.parameter u v phase x < H
  · rw [RoutedPhaseField.field, if_pos hStart] at hActive
    have hBox : ∀ i, |x i - SegmentField.start u v phase i| < FeatureSupport.radius H h := by
      cases hPrevious : PhaseAdjacency.previous P S u v phase with
      | none =>
          rw [RoutedPhaseField.startRoutine, hPrevious] at hActive
          obtain ⟨hLow, hNormal⟩ := FeatureSupport.taper_nondefault u v phase x H h _ hH hPositive hActive
          have hOffset : |RoutedPhaseField.parameter u v phase x - 0| ≤ H := by
            rw [sub_zero, abs_le]
            exact ⟨hLow.le, hStart.le⟩
          simpa [OrthogonalProjection.point] using cap_box_lt u v phase x H h 0 hH.le hPositive hOffset hNormal
      | some route =>
          rw [RoutedPhaseField.startRoutine, hPrevious] at hActive
          have hIn : 0 ≤ RationalCornerCut.incomingOffset (SegmentField.start u v phase)
              (SegmentField.tangent route.1.1 route.1.2 route.2) x H := by
            simpa [FeatureSupport.inPiece, hStart, hPrevious] using hPiece
          have hOut : 0 < RationalCornerCut.outgoingOffset (SegmentField.start u v phase) (SegmentField.tangent u v phase) x H := by
            change 0 < H - RoutedPhaseField.parameter u v phase x
            linarith
          exact corner_box_lt _ route.1.1 route.1.2 u v route.2 phase x H h hH.le hPositive hIn hOut.le (by linarith) hActive
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    intro block i
    have h := hBox (SegmentField.coordinateIndex (some (block, i)))
    simpa [EndpointCaps.body, ← PhaseAdjacency.point_coordinate u v phase 0, OrthogonalProjection.point] using h
  · by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
    · rw [RoutedPhaseField.field, if_neg hStart, if_pos hFinish] at hActive
      have hBox : ∀ i, |x i - SegmentField.finish u v phase i| < FeatureSupport.radius H h := by
        cases hNext : PhaseAdjacency.next P S u v phase with
        | none =>
            rw [RoutedPhaseField.finishRoutine, hNext] at hActive
            obtain ⟨hLow, hNormal⟩ := FeatureSupport.taper_nondefault u v phase x H h _ hH hPositive hActive
            change -H < 1 - RoutedPhaseField.parameter u v phase x at hLow
            have hOffset : |RoutedPhaseField.parameter u v phase x - 1| ≤ H := by
              rw [abs_le]
              constructor <;> linarith
            have h := cap_box_lt u v phase x H h 1 hH.le hPositive hOffset hNormal
            intro i
            have hFinishPoint : OrthogonalProjection.point (SegmentField.start u v phase)
                (SegmentField.finish u v phase) 1 i = SegmentField.finish u v phase i := by
              simp [OrthogonalProjection.point, OrthogonalProjection.difference]
            simpa only [hFinishPoint] using h i
        | some route =>
            rw [RoutedPhaseField.finishRoutine, hNext] at hActive
            have hOut : 0 ≤ RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
                (SegmentField.tangent route.1.1 route.1.2 route.2) x H := by
              simpa [FeatureSupport.inPiece, hStart, hFinish, hNext] using hPiece
            have hIn : 0 < RationalCornerCut.incomingOffset (SegmentField.finish u v phase) (SegmentField.tangent u v phase) x H := by
              unfold RationalCornerCut.incomingOffset SegmentField.tangent
              rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hEdge.2.2 phase)]
              change 0 < RoutedPhaseField.parameter u v phase x - 1 + H
              linarith
            exact corner_box_lt _ u v route.1.1 route.1.2 phase route.2 x H h hH.le hPositive hIn.le hOut (by linarith) hActive
      refine ⟨1, by norm_num, by norm_num, ?_⟩
      intro block i
      have h := hBox (SegmentField.coordinateIndex (some (block, i)))
      simpa [EndpointCaps.body, ← PhaseAdjacency.point_coordinate u v phase 1,
        OrthogonalProjection.point, OrthogonalProjection.difference] using h
    · rw [RoutedPhaseField.field, if_neg hStart, if_neg hFinish] at hActive
      let t := RoutedPhaseField.parameter u v phase x
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hNormal := FeatureSupport.straight_nondefault_normal u v phase x h hPositive hActive
      refine ⟨t, ht0, ht1, ?_⟩
      intro block i
      have hCoord := normal_coordinate_lt _ h hPositive hNormal (SegmentField.coordinateIndex (some (block, i)))
      have hAbs : |EndpointCaps.body x block i - RationalTube.point u v phase t block i| =
          |OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x
            (SegmentField.coordinateIndex (some (block, i)))| := by
        rw [← PhaseAdjacency.point_coordinate u v phase t]
        dsimp [EndpointCaps.body, OrthogonalProjection.normal, OrthogonalProjection.projection,
          OrthogonalProjection.difference, t, RoutedPhaseField.parameter]
        exact abs_sub_comm _ _
      rw [hAbs]
      dsimp [FeatureSupport.radius]
      linarith

/-- A strict tube witness persists as a closed witness on a positive ball. -/
theorem fits_stable_of_strict_tube {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (r t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hTube : ∀ block i, |EndpointCaps.body x block i - RationalTube.point u v phase t block i| < r) :
    Stable (fun y => RationalTube.Fits (EndpointCaps.body y) u v phase r) x := by
  have hCoordinate : ∀ index : Fin 3 × Fin N,
      Stable (fun y => |EndpointCaps.body y index.1 index.2 - RationalTube.point u v phase t index.1 index.2| < r) x := by
    rintro ⟨block, i⟩
    let coord := AffineTubeTests.coordinate (SegmentField.coordinateIndex (some (block, i)))
    let c := RationalTube.point u v phase t block i
    have hLow := stable_negative (AffineTubeTests.sub (AffineTubeTests.constant (c - r)) coord) x (by
      have h := (abs_lt.mp (hTube block i)).1
      dsimp only [EndpointCaps.body] at h
      simp [coord, c]
      linarith)
    have hHigh := stable_negative (AffineTubeTests.sub coord (AffineTubeTests.constant (c + r))) x (by
      have h := (abs_lt.mp (hTube block i)).2
      dsimp only [EndpointCaps.body] at h
      simp [coord, c]
      linarith)
    exact (hLow.and hHigh).mono (by
      intro y hy
      rw [abs_lt]
      dsimp only [EndpointCaps.body]
      simp [coord, c] at hy
      constructor <;> linarith [hy.1, hy.2])
  exact (stable_of_all _ x hCoordinate).mono (by
    intro y hy
    apply (RationalTube.fits_iff _ _ _ _ _).mpr
    exact ⟨t, ht0, ht1, fun block i => (hy (block, i)).le⟩)

end StrictTubeSupport
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
