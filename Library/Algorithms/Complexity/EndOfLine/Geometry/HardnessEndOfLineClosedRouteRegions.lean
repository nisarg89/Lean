import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffineNeighborhoods
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffinePieceTests
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholePhaseLipschitz
import Mathlib.Tactic

/-!
# Every literal valid-route region is a finite union of closed polyhedra

The strict implementation cuts do not make the geometric region open:
its start wedge, middle slab, and finish wedge admit an equivalent union
of three closed regions. Thus a route absent at one query is absent in a
whole rational neighborhood. This is the first half of continuity of the
actual finite selector.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ClosedRouteRegions

open AffineNeighborhoods RationalHyperplaneGluing

/-- Closed start and finish wedge guards attached to fixed pointer values. -/
def startGuard {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : ClosedFormula (3 * N + 1) :=
  match PhaseAdjacency.previous P S u v phase with
  | none => .truth
  | some route => .atom (AffineTubeTests.scale (-1)
      (AffinePieceTests.incomingForm (SegmentField.start u v phase)
        (SegmentField.tangent route.1.1 route.1.2 route.2) H))

def finishGuard {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : ClosedFormula (3 * N + 1) :=
  match PhaseAdjacency.next P S u v phase with
  | none => .truth
  | some route => .atom (AffineTubeTests.scale (-1)
      (AffinePieceTests.outgoingForm (SegmentField.finish u v phase)
        (SegmentField.tangent route.1.1 route.1.2 route.2) H))

def piece {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) : ClosedFormula (3 * N + 1) :=
  .disj (.conj (.atom (WholePhaseLipschitz.parameterCut u v phase H)) (startGuard P S u v phase H))
    (.disj
      (.conj (.atom (AffineTubeTests.scale (-1) (WholePhaseLipschitz.parameterCut u v phase H)))
        (.atom (WholePhaseLipschitz.parameterCut u v phase (1 - H))))
      (.conj (.atom (AffineTubeTests.scale (-1) (WholePhaseLipschitz.parameterCut u v phase (1 - H))))
        (finishGuard P S u v phase H)))

@[simp] theorem startGuard_holds {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) (x : Fin (3 * N + 1) → ℚ) :
    (startGuard P S u v phase H).Holds x ↔
      (match PhaseAdjacency.previous P S u v phase with
      | none => True
      | some route => 0 ≤ RationalCornerCut.incomingOffset (SegmentField.start u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) x H) := by
  cases hPrevious : PhaseAdjacency.previous P S u v phase <;>
    simp [startGuard, hPrevious, ClosedFormula.Holds]

@[simp] theorem finishGuard_holds {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) (x : Fin (3 * N + 1) → ℚ) :
    (finishGuard P S u v phase H).Holds x ↔
      (match PhaseAdjacency.next P S u v phase with
      | none => True
      | some route => 0 ≤ RationalCornerCut.outgoingOffset (SegmentField.finish u v phase)
          (SegmentField.tangent route.1.1 route.1.2 route.2) x H) := by
  cases hNext : PhaseAdjacency.next P S u v phase <;>
    simp [finishGuard, hNext, ClosedFormula.Holds]

/-- Exact closed-region normal form, including both longitudinal ties. -/
theorem piece_holds {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (H : ℚ) (hWidth : 2 * H ≤ 1)
    (x : Fin (3 * N + 1) → ℚ) :
    (piece P S u v phase H).Holds x ↔ FeatureSupport.inPiece P S u v phase x H := by
  have hDNF : (piece P S u v phase H).Holds x ↔
      (RoutedPhaseField.parameter u v phase x ≤ H ∧ (startGuard P S u v phase H).Holds x) ∨
      (H ≤ RoutedPhaseField.parameter u v phase x ∧ RoutedPhaseField.parameter u v phase x ≤ 1 - H) ∨
      (1 - H ≤ RoutedPhaseField.parameter u v phase x ∧ (finishGuard P S u v phase H).Holds x) := by
    simp only [piece, ClosedFormula.Holds, WholePhaseLipschitz.parameterCut_eval, AffineTubeTests.scale_eval]
    constructor <;> intro h <;> rcases h with h | h | h
    · exact Or.inl ⟨by linarith [h.1], h.2⟩
    · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Or.inr (Or.inr ⟨by linarith [h.1], h.2⟩)
    · exact Or.inl ⟨by linarith [h.1], h.2⟩
    · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Or.inr (Or.inr ⟨by linarith [h.1], h.2⟩)
  rw [hDNF]
  by_cases hStart : RoutedPhaseField.parameter u v phase x < H
  · have hNotFinish : ¬ 1 - H ≤ RoutedPhaseField.parameter u v phase x := by linarith
    simp only [FeatureSupport.inPiece, if_pos hStart]
    have hGuard := startGuard_holds P S u v phase H x
    constructor
    · rintro (h | h | h)
      · exact hGuard.mp h.2
      · exact False.elim (by linarith [h.1])
      · exact False.elim (hNotFinish h.1)
    · intro h
      exact Or.inl ⟨hStart.le, hGuard.mpr h⟩
  · by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
    · have hNotStart : ¬ RoutedPhaseField.parameter u v phase x ≤ H := by linarith
      simp only [FeatureSupport.inPiece, if_neg hStart, if_pos hFinish]
      have hGuard := finishGuard_holds P S u v phase H x
      constructor
      · rintro (h | h | h)
        · exact False.elim (hNotStart h.1)
        · exact False.elim (by linarith [h.2])
        · exact hGuard.mp h.2
      · intro h
        exact Or.inr (Or.inr ⟨hFinish.le, hGuard.mpr h⟩)
    · simp only [FeatureSupport.inPiece, if_neg hStart, if_neg hFinish]
      exact iff_true_intro (Or.inr (Or.inl ⟨le_of_not_gt hStart, le_of_not_gt hFinish⟩))

def all {D : ℕ} : List (Cut D) → ClosedFormula D
  | [] => .truth
  | cut :: cuts => .conj (.atom cut) (all cuts)

@[simp] theorem all_holds {D : ℕ} (cuts : List (Cut D)) (x : Fin D → ℚ) :
    (all cuts).Holds x ↔ AffineTubeTests.Satisfies cuts x := by
  induction cuts with
  | nil => simp [all, ClosedFormula.Holds, AffineTubeTests.Satisfies]
  | cons cut cuts ih => simp [all, ClosedFormula.Holds, AffineTubeTests.Satisfies, ih]

noncomputable def route {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (r : FiniteLocalRoutes.Route N) (H h : ℚ) : ClosedFormula (3 * N + 1) := by
  classical
  exact .conj (if IsEdge E.predecessor E.successor r.1.1 r.1.2 then .truth else .falsity)
    (.conj (all (AffineTubeTests.tests r.1.1 r.1.2 r.2 (FeatureSupport.radius H h)))
      (piece E.predecessor E.successor r.1.1 r.1.2 r.2 H))

theorem route_holds {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (r : FiniteLocalRoutes.Route N) (H h : ℚ) (hWidth : 2 * H ≤ 1)
    (x : Fin (3 * N + 1) → ℚ) :
    (route E r H h).Holds x ↔ r ∈ AffineSelectorModel.globalValid E x H h := by
  classical
  by_cases hEdge : IsEdge E.predecessor E.successor r.1.1 r.1.2 <;>
    simp [route, ClosedFormula.Holds, all_holds, AffineTubeTests.satisfies_tests_iff,
      piece_holds E.predecessor E.successor r.1.1 r.1.2 r.2 H hWidth,
      AffineSelectorModel.globalValid, hEdge]

/-- Every currently absent route stays absent near the query. -/
theorem absent_stable {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (r : FiniteLocalRoutes.Route N) (H h : ℚ) (hWidth : 2 * H ≤ 1)
    (x : Fin (3 * N + 1) → ℚ) (hAbsent : r ∉ AffineSelectorModel.globalValid E x H h) :
    Stable (fun y => r ∉ AffineSelectorModel.globalValid E y H h) x := by
  have hNot : ¬ (route E r H h).Holds x := by rw [route_holds E r H h hWidth]; exact hAbsent
  exact ((route E r H h).stable_not x hNot).mono (by intro y hy; rwa [route_holds E r H h hWidth] at hy)

/-- Finiteness excludes every absent route simultaneously, independently
of the number of routes. The radius may be tiny; no algorithm computes it. -/
theorem no_new_routes_nearby {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (H h : ℚ) (hWidth : 2 * H ≤ 1) (x : Fin (3 * N + 1) → ℚ) :
    Stable (fun y => ∀ r ∈ AffineSelectorModel.globalValid E y H h,
      r ∈ AffineSelectorModel.globalValid E x H h) x := by
  classical
  have h : ∀ r : FiniteLocalRoutes.Route N,
      Stable (fun y => r ∉ AffineSelectorModel.globalValid E x H h →
        r ∉ AffineSelectorModel.globalValid E y H h) x := by
    intro r
    by_cases hr : r ∈ AffineSelectorModel.globalValid E x H h
    · exact (stable_true x).mono (by intro y _ hAbsent; exact False.elim (hAbsent hr))
    · exact (absent_stable E r H h hWidth x hr).mono (by intro y hy _; exact hy)
  exact (stable_of_all _ x h).mono (by
    intro y hy r hr
    by_contra hAbsent
    exact hy r hAbsent hr)

end ClosedRouteRegions
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
