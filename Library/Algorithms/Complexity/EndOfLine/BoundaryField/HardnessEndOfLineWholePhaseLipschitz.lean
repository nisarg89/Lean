import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholeCornerLipschitz
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalHyperplaneGluing
import Mathlib.Tactic

/-!
# The complete actual ordinary phase routine is globally Lipschitz

The start and finish routines are fixed actual corners or fixed actual
endpoint caps. Their whole-cube estimates therefore hold before any route
selection. The two literal longitudinal cuts are affine rational planes;
exact full-profile interface identities and rational hyperplane gluing
preserve one common constant through both switches. This proves the
whole-cube estimate for the actual piecewise phase routine, without
active-piece or same-branch assumptions.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace WholePhaseLipschitz

open ThreeShellField

/-- A phase-parameter threshold represented as a literal rational affine cut. -/
def parameterCut {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (offset : ℚ) :
    RationalHyperplaneGluing.Cut (3 * N + 1) where
  coefficient := fun i => SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)
  constant := -dot (SegmentField.tangent u v phase) (SegmentField.start u v phase) /
    squareNorm (SegmentField.tangent u v phase) - offset

theorem parameterCut_eval {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (offset : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    (parameterCut u v phase offset).eval x = RoutedPhaseField.parameter u v phase x - offset := by
  have hDot : dot (fun i => SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)) x =
      dot (SegmentField.tangent u v phase) x / squareNorm (SegmentField.tangent u v phase) := by
    unfold dot
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold RationalHyperplaneGluing.Cut.eval
  dsimp only [parameterCut]
  rw [hDot]
  unfold RoutedPhaseField.parameter OrthogonalProjection.lineParameter
  change dot (SegmentField.tangent u v phase) x / squareNorm (SegmentField.tangent u v phase) +
    (-dot (SegmentField.tangent u v phase) (SegmentField.start u v phase) /
      squareNorm (SegmentField.tangent u v phase) - offset) =
    dot (SegmentField.tangent u v phase) (OrthogonalProjection.difference (SegmentField.start u v phase) x) /
      squareNorm (SegmentField.tangent u v phase) - offset
  rw [OrthogonalProjection.dot_difference_right]
  ring

/-- One explicit common budget for the three actual phase routines. -/
def constant (N : ℕ) (H h : ℚ) : ℚ := max
  (WholeCornerLipschitz.fieldConstant (3 * N + 1) (PhaseCornerField.speed N) H h)
  (max (StraightCapLipschitz.capConstant N H h) (StraightCapLipschitz.straightConstant N h))

theorem startRoutine_close {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |RoutedPhaseField.startRoutine P S u v phase x H h i -
      RoutedPhaseField.startRoutine P S u v phase y H h i| ≤ constant N H h * δ := by
  have hH : 0 < H := by linarith
  cases hPrevious : PhaseAdjacency.previous P S u v phase with
  | none =>
      rw [RoutedPhaseField.startRoutine, hPrevious, RoutedPhaseField.startRoutine, hPrevious]
      exact (StraightCapLipschitz.start_cap_close u v hEdge.2.2 phase x y hx hy H h δ hH hPositive hδ hClose i).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ)
  | some route =>
      obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.previous_spec P S u v hEdge phase route hPrevious
      rw [RoutedPhaseField.startRoutine, hPrevious, RoutedPhaseField.startRoutine, hPrevious]
      exact (WholeCornerLipschitz.graph_corner_close _ (StraightCapLipschitz.start_in_cube u v phase)
        route.1.1 route.1.2 u v hEdge'.2.2 hEdge.2.2 route.2 phase hBlocks x y hx hy H h δ hPositive hGap hδ hClose i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)

theorem finishRoutine_close {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |RoutedPhaseField.finishRoutine P S u v phase x H h i -
      RoutedPhaseField.finishRoutine P S u v phase y H h i| ≤ constant N H h * δ := by
  have hH : 0 < H := by linarith
  cases hNext : PhaseAdjacency.next P S u v phase with
  | none =>
      rw [RoutedPhaseField.finishRoutine, hNext, RoutedPhaseField.finishRoutine, hNext]
      exact (StraightCapLipschitz.finish_cap_close u v hEdge.2.2 phase x y hx hy H h δ hH hPositive hδ hClose i).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ)
  | some route =>
      obtain ⟨hEdge', hBlocks, hVertex⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
      have hv : StrongSpernerDisplacement.InUnitCube (SegmentField.finish u v phase) := by
        rw [hVertex]
        exact StraightCapLipschitz.start_in_cube route.1.1 route.1.2 route.2
      rw [RoutedPhaseField.finishRoutine, hNext, RoutedPhaseField.finishRoutine, hNext]
      exact (WholeCornerLipschitz.graph_corner_close _ hv u v route.1.1 route.1.2 hEdge.2.2 hEdge'.2.2
        phase route.2 hBlocks x y hx hy H h δ hPositive hGap hδ hClose i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)

/-- The straight/final portion written with a closed affine selector. -/
def afterStart {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  if RoutedPhaseField.parameter u v phase x ≤ 1 - H then PhaseCornerField.straightField u v phase x h
  else RoutedPhaseField.finishRoutine P S u v phase x H h

theorem afterStart_close {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |afterStart P S u v phase x H h i - afterStart P S u v phase y H h i| ≤ constant N H h * δ := by
  have hGlue := RationalHyperplaneGluing.piecewise_close (parameterCut u v phase (1 - H))
    (fun z => PhaseCornerField.straightField u v phase z h)
    (fun z => RoutedPhaseField.finishRoutine P S u v phase z H h) (constant N H h)
    (by
      intro a b ha hb _ _ ε hε hab j
      exact (StraightCapLipschitz.straight_close u v hEdge.2.2 phase a b ha hb h ε hPositive hε hab j).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε))
    (by
      intro a b ha hb _ _ ε hε hab j
      exact finishRoutine_close P S u v hEdge phase a b ha hb H h ε hPositive hGap hε hab j)
    (by
      intro z _ hCut
      rw [parameterCut_eval] at hCut
      have hParameter : RoutedPhaseField.parameter u v phase z = 1 - H := by linarith
      exact (RoutedPhaseField.finishRoutine_on_cut P S u v hEdge phase z H h hPositive hGap hParameter).symm)
    x y hx hy δ hδ hClose i
  simpa only [parameterCut_eval, sub_nonpos, afterStart, ite_apply] using hGlue

/-- The strict original start selector equals its closed version because
the entire cut plane was proved to agree, not merely its path center. -/
theorem field_eq_closed_start {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1) :
    RoutedPhaseField.field P S u v phase x H h =
      if RoutedPhaseField.parameter u v phase x ≤ H then RoutedPhaseField.startRoutine P S u v phase x H h
      else afterStart P S u v phase x H h := by
  by_cases hStart : RoutedPhaseField.parameter u v phase x < H
  · simp [RoutedPhaseField.field, hStart, hStart.le]
  · by_cases hAtCut : RoutedPhaseField.parameter u v phase x = H
    · have hNotFinish : ¬ 1 - H < RoutedPhaseField.parameter u v phase x := by rw [hAtCut]; linarith
      rw [RoutedPhaseField.field, if_neg hStart, if_neg hNotFinish, if_pos hAtCut.le]
      exact (RoutedPhaseField.startRoutine_on_cut P S u v hEdge phase x H h hPositive hGap hAtCut).symm
    · have hNotClosed : ¬ RoutedPhaseField.parameter u v phase x ≤ H := by
        intro hLe
        exact hAtCut (le_antisymm hLe (le_of_not_gt hStart))
      rw [RoutedPhaseField.field, if_neg hStart, if_neg hNotClosed]
      unfold afterStart
      by_cases hFinish : 1 - H < RoutedPhaseField.parameter u v phase x
      · rw [if_pos hFinish, if_neg (not_le.mpr hFinish)]
      · rw [if_neg hFinish, if_pos (le_of_not_gt hFinish)]

/-- The actual whole ordinary phase routine is globally Lipschitz on the
cube, with one explicit common polynomially bounded rational constant. -/
theorem field_close {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hWidth : 2 * H ≤ 1) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |RoutedPhaseField.field P S u v phase x H h i - RoutedPhaseField.field P S u v phase y H h i| ≤ constant N H h * δ := by
  rw [field_eq_closed_start P S u v hEdge phase x H h hPositive hGap hWidth,
    field_eq_closed_start P S u v hEdge phase y H h hPositive hGap hWidth]
  have hGlue := RationalHyperplaneGluing.piecewise_close (parameterCut u v phase H)
    (fun z => RoutedPhaseField.startRoutine P S u v phase z H h)
    (fun z => afterStart P S u v phase z H h) (constant N H h)
    (by
      intro a b ha hb _ _ ε hε hab j
      exact startRoutine_close P S u v hEdge phase a b ha hb H h ε hPositive hGap hε hab j)
    (by
      intro a b ha hb _ _ ε hε hab j
      exact afterStart_close P S u v hEdge phase a b ha hb H h ε hPositive hGap hε hab j)
    (by
      intro z _ hCut
      rw [parameterCut_eval] at hCut
      have hParameter : RoutedPhaseField.parameter u v phase z = H := by linarith
      rw [RoutedPhaseField.startRoutine_on_cut P S u v hEdge phase z H h hPositive hGap hParameter]
      have hBound : RoutedPhaseField.parameter u v phase z ≤ 1 - H := by rw [hParameter]; linarith
      rw [afterStart, if_pos hBound])
    x y hx hy δ hδ hClose i
  simpa only [parameterCut_eval, sub_nonpos, ite_apply] using hGlue

end WholePhaseLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
