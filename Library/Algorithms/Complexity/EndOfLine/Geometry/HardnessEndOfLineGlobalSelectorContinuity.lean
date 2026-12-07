import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineStableActiveCover
import Mathlib.Tactic

/-!
# Continuity of the literal finite-route global field

Closed route regions prevent new candidates appearing near a query. Stable
active coverage prevents a nondefault value from disappearing into an empty
list. Every remaining nearby candidate already belongs to the query's own
common-value list, so its globally Lipschitz phase template gives the local
continuity estimate. The lower boundary patch is then glued across its
exact incoming cut. No continuity or local-cover premise is left to callers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace GlobalSelectorContinuity

open AffineNeighborhoods

/-- Removing the optimization filter makes the selected upper value equal
to every valid candidate, including candidates whose value is default. -/
theorem upperField_eq_valid {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (route : FiniteLocalRoutes.Route N) (hRoute : route ∈ AffineSelectorModel.globalValid E x H h) :
    SourcePatchedGlobalField.upperField E x H h = SourcePatchedGlobalField.phaseField E route.1.1 route.1.2 route.2 x H h := by
  have hLocal := (AffineSelectorModel.globalValid_same_members E x H h hRadius route).mpr hRoute
  rw [AffineSelectorModel.upperField_eq_pure E x H h hPositive hGap hWidth hRadius hLocalWidth]
  cases hList : AffineSelectorModel.localValid E x H h with
  | nil => simp [hList] at hLocal
  | cons selected rest =>
      exact AffineSelectorModel.localValid_common E x H h hPositive hGap hWidth hRadius hLocalWidth
        selected (by simp [hList]) route hLocal

/-- At a query in the closed upper half, the upper selector is continuous
against all nearby cube queries, including queries across the incoming cut. -/
theorem upper_continuous_at {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (H h : ℚ) (hHeight : SourcePatchedGlobalField.entranceCut H ≤ x 0)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ η : ℚ, 0 < η ∧ ∀ y, StrongSpernerDisplacement.InUnitCube y → Near x y η →
      ∀ i, |SourcePatchedGlobalField.upperField E x H h i - SourcePatchedGlobalField.upperField E y H h i| ≤ ε := by
  classical
  let K := GlobalPatternBound.constant N H h
  have hK : 0 ≤ K := GlobalPatternBound.constant_nonnegative N H h hPositive
  have hNew := ClosedRouteRegions.no_new_routes_nearby E H h hWidth.le x
  have hCover : Stable (fun y => SourcePatchedGlobalField.upperField E x H h ≠ SegmentField.defaultVector N →
      AffineSelectorModel.globalValid E y H h ≠ []) x := by
    by_cases hDefault : SourcePatchedGlobalField.upperField E x H h = SegmentField.defaultVector N
    · exact (stable_true x).mono (by intro y _ hNot; exact False.elim (hNot hDefault))
    · exact (StableActiveCover.upper_nondefault_cover E x H h hHeight hPositive hGap hWidth hDefault).mono
        (by intro y hy _; exact hy)
  obtain ⟨θ, hθ, hStable⟩ := hNew.and hCover
  let ηε := ε / (K + 1)
  have hηε : 0 < ηε := div_pos hε (by linarith)
  have hProduct : (K + 1) * ηε = ε := by dsimp [ηε]; field_simp
  have hBound : K * ηε ≤ ε := by nlinarith
  refine ⟨min θ ηε, lt_min hθ hηε, ?_⟩
  intro y hy hNear i
  have hNearθ : Near x y θ := fun j => (hNear j).trans (min_le_left _ _)
  have hNearε : Near x y ηε := fun j => (hNear j).trans (min_le_right _ _)
  obtain ⟨hNoNew, hNonempty⟩ := hStable y hNearθ
  cases hList : AffineSelectorModel.globalValid E y H h with
  | nil =>
      have hAtX : SourcePatchedGlobalField.upperField E x H h = SegmentField.defaultVector N := by
        by_contra hNot
        exact hNonempty hNot hList
      have hAtY : SourcePatchedGlobalField.upperField E y H h = SegmentField.defaultVector N := by
        rw [AffineSelectorModel.upperField_eq_static E y H h hPositive hGap hWidth.le hRadius hLocalWidth, hList]
        rfl
      rw [hAtX, hAtY, sub_self, abs_zero]
      exact hε.le
  | cons route rest =>
      have hMemberY : route ∈ AffineSelectorModel.globalValid E y H h := by simp [hList]
      have hMemberX := hNoNew route hMemberY
      have hEdge : IsEdge E.predecessor E.successor route.1.1 route.1.2 := by
        have hMember := hMemberX
        simp only [AffineSelectorModel.globalValid, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
          true_and, decide_eq_true_eq] at hMember
        exact hMember.1
      rw [upperField_eq_valid E x H h hPositive hGap hWidth.le hRadius hLocalWidth route hMemberX,
        upperField_eq_valid E y H h hPositive hGap hWidth.le hRadius hLocalWidth route hMemberY]
      exact (WholePatchedPhaseLipschitz.phaseField_close E route.1.1 route.1.2 hEdge route.2 x y hx hy
        H h ηε hPositive hGap hWidth.le hηε.le hNearε i).trans
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hηε.le).trans hBound)

/-- A whole-cube common Lipschitz estimate supplies the explicit rational
continuity modulus used by the finite affine gluing theorem. -/
theorem continuous_of_close {D : ℕ} (F : (Fin D → ℚ) → Fin D → ℚ) (K : ℚ) (hK : 0 ≤ K)
    (hClose : ∀ x y, StrongSpernerDisplacement.InUnitCube x → StrongSpernerDisplacement.InUnitCube y →
      ∀ δ : ℚ, 0 ≤ δ → Near x y δ → ∀ i, |F x i - F y i| ≤ K * δ) :
    RationalAffineContinuousGluing.CoordinateContinuousOn F StrongSpernerDisplacement.InUnitCube := by
  intro x hx ε hε
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hProduct : (K + 1) * η = ε := by dsimp [η]; field_simp
  refine ⟨η, hη, ?_⟩
  intro y hy hNear i
  exact (hClose x y hx hy η hη.le hNear i).trans (by nlinarith)

/-- Continuity of the actual complete boundary-patched global field. -/
theorem field_continuous {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1) :
    RationalAffineContinuousGluing.CoordinateContinuousOn (fun x => SourcePatchedGlobalField.field E x H h)
      StrongSpernerDisplacement.InUnitCube := by
  let K := GlobalPatternBound.constant N H h
  have hK : 0 ≤ K := GlobalPatternBound.constant_nonnegative N H h hPositive
  have hPatch : RationalAffineContinuousGluing.CoordinateContinuousOn
      (fun x => EntranceBoundaryPatch.field E.source x h) StrongSpernerDisplacement.InUnitCube := by
    apply continuous_of_close _ K hK
    intro x y hx hy δ hδ hNear i
    exact (BoundaryPatchLipschitz.field_close E.source x y hx hy h δ hPositive hδ hNear i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
  intro x hx ε hε
  by_cases hBelow : x 0 < SourcePatchedGlobalField.entranceCut H
  · obtain ⟨η, hη, hAt⟩ := hPatch x hx ε hε
    have hLower := stable_negative (GlobalPatternBound.heightCut H) x (by simp; linarith)
    obtain ⟨θ, hθ, hSide⟩ := hLower
    refine ⟨min η θ, lt_min hη hθ, ?_⟩
    intro y hy hNear i
    have hY : y 0 ≤ SourcePatchedGlobalField.entranceCut H := by
      have h := hSide y (fun j => (hNear j).trans (min_le_right _ _))
      change (GlobalPatternBound.heightCut H).eval y < 0 at h
      rw [GlobalPatternBound.heightCut_eval] at h
      linarith
    simp only [SourcePatchedGlobalField.field, if_pos hBelow.le, if_pos hY]
    exact hAt y hy (fun j => (hNear j).trans (min_le_left _ _)) i
  · have hUpper : SourcePatchedGlobalField.entranceCut H ≤ x 0 := le_of_not_gt hBelow
    obtain ⟨η, hη, hAtUpper⟩ := upper_continuous_at E x hx H h hUpper hPositive hGap hWidth hRadius hLocalWidth ε hε
    by_cases hAtCut : x 0 = SourcePatchedGlobalField.entranceCut H
    · obtain ⟨θ, hθ, hAtPatch⟩ := hPatch x hx ε hε
      refine ⟨min η θ, lt_min hη hθ, ?_⟩
      intro y hy hNear i
      by_cases hY : y 0 ≤ SourcePatchedGlobalField.entranceCut H
      · simp only [SourcePatchedGlobalField.field, if_pos hAtCut.le, if_pos hY]
        exact hAtPatch y hy (fun j => (hNear j).trans (min_le_right _ _)) i
      · simp only [SourcePatchedGlobalField.field, if_pos hAtCut.le, if_neg hY]
        rw [EntranceCutGluing.lower_eq_upper_at_cut E x H h hPositive hGap (by linarith) hRadius hAtCut]
        exact hAtUpper y hy (fun j => (hNear j).trans (min_le_left _ _)) i
    · have hAbove : SourcePatchedGlobalField.entranceCut H < x 0 := lt_of_le_of_ne hUpper (Ne.symm hAtCut)
      obtain ⟨θ, hθ, hSide⟩ := stable_positive (GlobalPatternBound.heightCut H) x (by simp; linarith)
      refine ⟨min η θ, lt_min hη hθ, ?_⟩
      intro y hy hNear i
      have hY : ¬ y 0 ≤ SourcePatchedGlobalField.entranceCut H := by
        have h := hSide y (fun j => (hNear j).trans (min_le_right _ _))
        change 0 < (GlobalPatternBound.heightCut H).eval y at h
        rw [GlobalPatternBound.heightCut_eval] at h
        linarith
      simp only [SourcePatchedGlobalField.field, if_neg (not_le_of_gt hAbove), if_neg hY]
      exact hAtUpper y hy (fun j => (hNear j).trans (min_le_left _ _)) i

/-- The actual global selector finally has an unconditional explicit
polynomial whole-cube Lipschitz bound, independent of the exponentially
indexed proof-only route list. -/
theorem field_close {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H < 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |SourcePatchedGlobalField.field E x H h i - SourcePatchedGlobalField.field E y H h i| ≤
      GlobalPatternBound.constant N H h * δ := by
  exact RationalAffineContinuousGluing.close_of_pattern_cube (GlobalPatternBound.cuts E H h)
    (fun z => SourcePatchedGlobalField.field E z H h) (GlobalPatternBound.constant N H h)
    (GlobalPatternBound.constant_nonnegative N H h hPositive)
    (field_continuous E H h hPositive hGap hWidth hRadius hLocalWidth)
    (by
      intro a b ha hb hPattern ε hε hab j
      exact GlobalPatternBound.field_close_of_pattern E a b ha hb H h ε hPositive hGap hWidth.le
        hRadius hLocalWidth hPattern hε hab j)
    x y hx hy δ hδ hClose i

end GlobalSelectorContinuity
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
