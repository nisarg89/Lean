import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineStrictTubeSupport
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholePhaseLipschitz
import Mathlib.Tactic

/-!
# Stable route charts at every nondefault ordinary phase value

A corner-wedge boundary need not be a default value. At its incoming
boundary the previous phase supplies a stable chart; at its outgoing
boundary the next phase does. At the two longitudinal cuts a nondefault
straight shell forces the other corner offset strictly positive. This
proves the actual local-cover fact, rather than assuming continuity of a
piecewise route selector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RobustPieceNeighborhoods

open AffineNeighborhoods ThreeShellField

def startPositive {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ) : Prop :=
  match PhaseAdjacency.previous P S u v phase with
  | none => True
  | some route => 0 < RationalCornerCut.incomingOffset (SegmentField.start u v phase)
      (SegmentField.tangent route.1.1 route.1.2 route.2) x H

def finishPositive {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ) : Prop :=
  match PhaseAdjacency.next P S u v phase with
  | none => True
  | some route => 0 < RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
      (SegmentField.tangent route.1.1 route.1.2 route.2) x H

/-- Weak longitudinal comparisons request strictness only of the wedge
that could become selected under an arbitrarily small perturbation. -/
def Robust {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ) : Prop :=
  (RoutedPhaseField.parameter u v phase x ≤ H → startPositive P S u v phase x H) ∧
  (1 - H ≤ RoutedPhaseField.parameter u v phase x → finishPositive P S u v phase x H)

theorem robust_inPiece {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ)
    (hRobust : Robust P S u v phase x H) : FeatureSupport.inPiece P S u v phase x H := by
  dsimp only [FeatureSupport.inPiece]
  split_ifs with hStart hFinish
  · have h := hRobust.1 hStart.le
    cases hPrevious : PhaseAdjacency.previous P S u v phase <;>
      simp_all [startPositive] <;> linarith
  · have h := hRobust.2 hFinish.le
    cases hNext : PhaseAdjacency.next P S u v phase <;>
      simp_all [finishPositive] <;> linarith

theorem startPositive_stable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ)
    (hPositive : startPositive P S u v phase x H) : Stable (fun y => startPositive P S u v phase y H) x := by
  cases hPrevious : PhaseAdjacency.previous P S u v phase with
  | none => simpa [startPositive, hPrevious] using stable_true x
  | some route =>
      have h := stable_positive
        (AffinePieceTests.incomingForm (SegmentField.start u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) H) x
        (by simpa [startPositive, hPrevious] using hPositive)
      simpa [startPositive, hPrevious] using h

theorem finishPositive_stable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ)
    (hPositive : finishPositive P S u v phase x H) : Stable (fun y => finishPositive P S u v phase y H) x := by
  cases hNext : PhaseAdjacency.next P S u v phase with
  | none => simpa [finishPositive, hNext] using stable_true x
  | some route =>
      have h := stable_positive
        (AffinePieceTests.outgoingForm (SegmentField.finish u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) H) x
        (by simpa [finishPositive, hNext] using hPositive)
      simpa [finishPositive, hNext] using h

/-- A robust chart's literal in-piece test remains true on a whole ball. -/
theorem inPiece_stable {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H : ℚ)
    (hRobust : Robust P S u v phase x H) : Stable (fun y => FeatureSupport.inPiece P S u v phase y H) x := by
  have hStart : Stable (fun y => H < RoutedPhaseField.parameter u v phase y ∨ startPositive P S u v phase y H) x := by
    by_cases hLe : RoutedPhaseField.parameter u v phase x ≤ H
    · exact (startPositive_stable P S u v phase x H (hRobust.1 hLe)).mono (by intro y hy; exact Or.inr hy)
    · have h := stable_positive (WholePhaseLipschitz.parameterCut u v phase H) x (by
        rw [WholePhaseLipschitz.parameterCut_eval]; linarith)
      exact h.mono (by intro y hy; rw [WholePhaseLipschitz.parameterCut_eval] at hy; exact Or.inl (by linarith))
  have hFinish : Stable (fun y => RoutedPhaseField.parameter u v phase y < 1 - H ∨ finishPositive P S u v phase y H) x := by
    by_cases hLe : 1 - H ≤ RoutedPhaseField.parameter u v phase x
    · exact (finishPositive_stable P S u v phase x H (hRobust.2 hLe)).mono (by intro y hy; exact Or.inr hy)
    · have h := stable_negative (WholePhaseLipschitz.parameterCut u v phase (1 - H)) x (by
        rw [WholePhaseLipschitz.parameterCut_eval]; linarith)
      exact h.mono (by intro y hy; rw [WholePhaseLipschitz.parameterCut_eval] at hy; exact Or.inl (by linarith))
  exact (hStart.and hFinish).mono (by
    intro y hy
    apply robust_inPiece
    constructor
    · intro hLe
      exact hy.1.elim (fun h => False.elim (by linarith)) id
    · intro hLe
      exact hy.2.elim (fun h => False.elim (by linarith)) id)

/-- On a nondefault straight shell, every existing transverse wedge
has a strictly positive offset. This includes both longitudinal cut ties. -/
theorem straight_startPositive {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hActive : PhaseCornerField.straightField u v phase x h ≠ SegmentField.defaultVector N) :
    startPositive P S u v phase x H := by
  cases hPrevious : PhaseAdjacency.previous P S u v phase with
  | none => simp [startPositive, hPrevious]
  | some route =>
      obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.previous_spec P S u v hEdge phase route hPrevious
      simp only [startPositive, hPrevious]
      by_contra hNot
      have hFar := CornerInterfaceGuards.outgoing_bad_offset_is_far route.1.1 route.1.2 u v hEdge'.2.2
        route.2 phase hBlocks x H h hPositive hGap (le_of_not_gt hNot)
      exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive hFar.le)

theorem straight_finishPositive {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hActive : PhaseCornerField.straightField u v phase x h ≠ SegmentField.defaultVector N) :
    finishPositive P S u v phase x H := by
  cases hNext : PhaseAdjacency.next P S u v phase with
  | none => simp [finishPositive, hNext]
  | some route =>
      obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
      simp only [finishPositive, hNext]
      by_contra hNot
      have hFar := CornerInterfaceGuards.incoming_bad_offset_is_far u v route.1.1 route.1.2 hEdge'.2.2
        phase route.2 hBlocks x H h hPositive hGap (le_of_not_gt hNot)
      exact hActive (EndpointCaps.profile_eq_default_of_far _ _ _ h hPositive hFar.le)

/-- A nondefault ordinary piece can always be represented by a robust
retained chart. A changed chart is exactly a neighbor at its straight cut,
so its parameter is at least H; this also controls the source override. -/
theorem active_robust_chart {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ∃ route : FiniteLocalRoutes.Route N,
      IsEdge P S route.1.1 route.1.2 ∧ Robust P S route.1.1 route.1.2 route.2 x H ∧
      RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h = RoutedPhaseField.field P S u v phase x H h ∧
      (route = ((u, v), phase) ∨ H ≤ RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x) := by
  by_cases hStart : RoutedPhaseField.parameter u v phase x < H
  · have hFinishFalse : ¬ 1 - H ≤ RoutedPhaseField.parameter u v phase x := by linarith
    cases hPrevious : PhaseAdjacency.previous P S u v phase with
    | none =>
        refine ⟨((u, v), phase), hEdge, ?_, rfl, Or.inl rfl⟩
        exact ⟨by simp [startPositive, hPrevious], by intro h; exact False.elim (hFinishFalse h)⟩
    | some route =>
        have hIn : 0 ≤ RationalCornerCut.incomingOffset (SegmentField.start u v phase)
            (SegmentField.tangent route.1.1 route.1.2 route.2) x H := by
          simpa [FeatureSupport.inPiece, hStart, hPrevious] using hPiece
        by_cases hInPositive : 0 < RationalCornerCut.incomingOffset (SegmentField.start u v phase)
            (SegmentField.tangent route.1.1 route.1.2 route.2) x H
        · refine ⟨((u, v), phase), hEdge, ?_, rfl, Or.inl rfl⟩
          exact ⟨by simpa [startPositive, hPrevious] using (fun _ => hInPositive),
            by intro h; exact False.elim (hFinishFalse h)⟩
        · have hInZero : RationalCornerCut.incomingOffset (SegmentField.start u v phase)
              (SegmentField.tangent route.1.1 route.1.2 route.2) x H = 0 := by linarith
          obtain ⟨hEdge', hBlocks, hVertex⟩ := PhaseAdjacency.previous_spec P S u v hEdge phase route hPrevious
          have hNext := NeighborFieldGluing.next_of_previous P S u v hEdge phase route hPrevious
          have hParameter : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x = 1 - H := by
            rw [← hVertex, RationalCornerCut.incomingOffset, SegmentField.tangent,
              CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish _ _ hEdge'.2.2 _)] at hInZero
            change RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x - 1 + H = 0 at hInZero
            linarith
          have hAgree := NeighborFieldGluing.adjacent_fields_agree P S route.1.1 route.1.2 hEdge' route.2
            ((u, v), phase) hNext x H h hPositive hGap hWidth.le (by rw [hParameter]) hStart.le
          refine ⟨route, hEdge', ?_, hAgree, Or.inr (by rw [hParameter]; linarith)⟩
          constructor
          · intro h
            rw [hParameter] at h
            exact False.elim (by linarith)
          · intro _
            simp only [finishPositive, hNext]
            rw [hVertex]
            change 0 < H - RoutedPhaseField.parameter u v phase x
            linarith
  · by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
    · have hStartFalse : ¬ RoutedPhaseField.parameter u v phase x ≤ H := by linarith
      cases hNext : PhaseAdjacency.next P S u v phase with
      | none =>
          refine ⟨((u, v), phase), hEdge, ?_, rfl, Or.inl rfl⟩
          exact ⟨by intro h; exact False.elim (hStartFalse h), by simp [finishPositive, hNext]⟩
      | some route =>
          have hOut : 0 ≤ RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
              (SegmentField.tangent route.1.1 route.1.2 route.2) x H := by
            simpa [FeatureSupport.inPiece, hStart, hFinish, hNext] using hPiece
          by_cases hOutPositive : 0 < RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
              (SegmentField.tangent route.1.1 route.1.2 route.2) x H
          · refine ⟨((u, v), phase), hEdge, ?_, rfl, Or.inl rfl⟩
            exact ⟨by intro h; exact False.elim (hStartFalse h),
              by simpa [finishPositive, hNext] using (fun _ => hOutPositive)⟩
          · have hOutZero : RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
                (SegmentField.tangent route.1.1 route.1.2 route.2) x H = 0 := by linarith
            obtain ⟨hEdge', hBlocks, hVertex⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
            have hPrevious := NeighborFieldGluing.previous_of_next P S u v hEdge phase route hNext
            have hParameter : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x = H := by
              rw [hVertex] at hOutZero
              change H - RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x = 0 at hOutZero
              linarith
            have hAgree := NeighborFieldGluing.adjacent_fields_agree P S u v hEdge phase route hNext
              x H h hPositive hGap hWidth.le hFinish.le (by rw [hParameter])
            refine ⟨route, hEdge', ?_, hAgree.symm, Or.inr (by rw [hParameter])⟩
            constructor
            · intro _
              simp only [startPositive, hPrevious]
              rw [← hVertex, RationalCornerCut.incomingOffset, SegmentField.tangent,
                CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish _ _ hEdge.2.2 _)]
              change 0 < RoutedPhaseField.parameter u v phase x - 1 + H
              linarith
            · intro h
              rw [hParameter] at h
              exact False.elim (by linarith)
    · have hStraight : RoutedPhaseField.field P S u v phase x H h = PhaseCornerField.straightField u v phase x h := by
        simp [RoutedPhaseField.field, hStart, hFinish]
      have hStraightActive : PhaseCornerField.straightField u v phase x h ≠ SegmentField.defaultVector N := by
        rwa [hStraight] at hActive
      refine ⟨((u, v), phase), hEdge, ?_, rfl, Or.inl rfl⟩
      exact ⟨fun _ => straight_startPositive P S u v hEdge phase x H h hPositive hGap hStraightActive,
        fun _ => straight_finishPositive P S u v hEdge phase x H h hPositive hGap hStraightActive⟩

/-- The robust chart has a whole neighborhood of valid route membership. -/
theorem robust_active_valid_stable {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRobust : Robust E.predecessor E.successor u v phase x H)
    (hActive : RoutedPhaseField.field E.predecessor E.successor u v phase x H h ≠ SegmentField.defaultVector N) :
    Stable (fun y => ((u, v), phase) ∈ AffineSelectorModel.globalValid E y H h) x := by
  have hH : 0 < H := by linarith
  have hPiece := robust_inPiece E.predecessor E.successor u v phase x H hRobust
  obtain ⟨t, ht0, ht1, hTube⟩ := StrictTubeSupport.ordinary_strict_tube E.predecessor E.successor
    u v hEdge phase x H h hH hPositive hWidth hPiece hActive
  have hFits := StrictTubeSupport.fits_stable_of_strict_tube u v phase x (FeatureSupport.radius H h) t ht0 ht1 hTube
  have hPieceStable := inPiece_stable E.predecessor E.successor u v phase x H hRobust
  exact (hFits.and hPieceStable).mono (by
    intro y hy
    classical
    simp [AffineSelectorModel.globalValid, hEdge, hy.1, hy.2])

end RobustPieceNeighborhoods
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
