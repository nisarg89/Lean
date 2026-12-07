import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholePhaseLipschitz
import Mathlib.Tactic

/-!
# Whole-cube Lipschitz bound for every actual source-patched phase

The source outgoing-cut handoff also holds below the vertical incoming
cut: a failed incoming offset forces both routines into the same outer
default shell. Consequently the source override can be glued across its
entire rational affine cut, not just the upper half. Every retained patched
phase, including the distinguished source, has the same uniform whole-cube
constant. The remaining quantitative task is gluing the finite route
selector itself.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace WholePatchedPhaseLipschitz

/-- Full source outgoing-cut identity without an upper-half premise. -/
theorem source_cut_full {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hParameter : RoutedPhaseField.parameter E.source v .first x = H) :
    EntranceField.corner E.source v x H h = RoutedPhaseField.field E.predecessor E.successor E.source v .first x H h := by
  have hVertex : EntranceField.finish E.source = SegmentField.start E.source v .first := by simp [EntranceField.finish]
  have hOut : RationalCornerCut.outgoingOffset (EntranceField.finish E.source)
      (SegmentField.tangent E.source v .first) x H = 0 := by
    rw [hVertex]
    change H - RoutedPhaseField.parameter E.source v .first x = 0
    rw [hParameter, sub_self]
  by_cases hIn : 0 < RationalCornerCut.incomingOffset (EntranceField.finish E.source) (EntranceField.tangent N) x H
  · rw [EntranceField.corner_outgoing_interface E.source v x H h hOut hIn]
    have hNotStart : ¬ RoutedPhaseField.parameter E.source v .first x < H := by simp [hParameter]
    have hNotFinish : ¬ 1 - H < RoutedPhaseField.parameter E.source v .first x := by rw [hParameter]; linarith
    simp [RoutedPhaseField.field, hNotStart, hNotFinish]
  · have hBad := le_of_not_gt hIn
    have hHeightFar : 3 * h ≤ |3 / 4 - x 0| := by
      rw [RationalCornerCut.incomingOffset, SourcePatchedGlobalField.vertical_relativeParameter] at hBad
      have hNonnegative : 0 ≤ (3 : ℚ) / 4 - x 0 := by linarith
      rw [abs_of_nonneg hNonnegative]
      linarith
    rw [GlobalBoundary.ordinary_field_default_of_height_far E.predecessor E.successor E.source v .first x H h hPositive hHeightFar]
    unfold EntranceField.corner RationalCornerGuard.field
    rw [hOut, add_zero, if_neg hIn]

/-- The strict implementation equals a closed selector across the whole
source-first cut plane, using the complete profile identity above. -/
theorem phaseField_source_eq_closed {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1) :
    SourcePatchedGlobalField.phaseField E E.source v .first x H h =
      if RoutedPhaseField.parameter E.source v .first x ≤ H then EntranceField.corner E.source v x H h
      else RoutedPhaseField.field E.predecessor E.successor E.source v .first x H h := by
  by_cases hStart : RoutedPhaseField.parameter E.source v .first x < H
  · simp [SourcePatchedGlobalField.phaseField, hStart, hStart.le]
  · by_cases hAtCut : RoutedPhaseField.parameter E.source v .first x = H
    · simp only [SourcePatchedGlobalField.phaseField, true_and, if_neg hStart, if_pos hAtCut.le]
      exact (source_cut_full E v x H h hPositive hGap hWidth hAtCut).symm
    · have hNotClosed : ¬ RoutedPhaseField.parameter E.source v .first x ≤ H := by
        intro hLe
        exact hAtCut (le_antisymm hLe (le_of_not_gt hStart))
      simp [SourcePatchedGlobalField.phaseField, hStart, hNotClosed]

/-- Every retained actual patched phase has a whole-cube estimate, with
no active-wedge, selector, shell, or branch-agreement assumption. -/
theorem phaseField_close {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hWidth : 2 * H ≤ 1) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |SourcePatchedGlobalField.phaseField E u v phase x H h i - SourcePatchedGlobalField.phaseField E u v phase y H h i| ≤
      WholePhaseLipschitz.constant N H h * δ := by
  by_cases hSourcePhase : u = E.source ∧ phase = .first
  · rcases hSourcePhase with ⟨rfl, rfl⟩
    rw [phaseField_source_eq_closed E v x H h hPositive hGap hWidth,
      phaseField_source_eq_closed E v y H h hPositive hGap hWidth]
    have hGlue := RationalHyperplaneGluing.piecewise_close (WholePhaseLipschitz.parameterCut E.source v .first H)
      (fun z => EntranceField.corner E.source v z H h)
      (fun z => RoutedPhaseField.field E.predecessor E.successor E.source v .first z H h)
      (WholePhaseLipschitz.constant N H h)
      (by
        intro a b ha hb _ _ ε hε hab j
        exact (WholeCornerLipschitz.source_corner_close E.source v hEdge.2.2 a b ha hb H h ε hPositive hGap hε hab j).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
      (by
        intro a b ha hb _ _ ε hε hab j
        exact WholePhaseLipschitz.field_close E.predecessor E.successor E.source v hEdge .first a b ha hb H h ε
          hPositive hGap hWidth hε hab j)
      (by
        intro z _ hCut
        rw [WholePhaseLipschitz.parameterCut_eval] at hCut
        apply source_cut_full E v z H h hPositive hGap hWidth
        linarith)
      x y hx hy δ hδ hClose i
    simpa only [WholePhaseLipschitz.parameterCut_eval, sub_nonpos, ite_apply] using hGlue
  · have hOverrideFalse : ∀ z, ¬ (u = E.source ∧ phase = .first ∧ RoutedPhaseField.parameter u v phase z < H) := by
      intro z h
      exact hSourcePhase ⟨h.1, h.2.1⟩
    rw [SourcePatchedGlobalField.phaseField, if_neg (hOverrideFalse x),
      SourcePatchedGlobalField.phaseField, if_neg (hOverrideFalse y)]
    exact WholePhaseLipschitz.field_close E.predecessor E.successor u v hEdge phase x y hx hy H h δ
      hPositive hGap hWidth hδ hClose i

end WholePatchedPhaseLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
