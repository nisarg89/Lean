import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineClosedRouteRegions
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineJoinedSourceChart
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalAffineContinuousGluing
import Mathlib.Tactic

/-!
# Actual global field: finite affine patterns and a common pattern bound

The proof-only route enumeration supplies finitely many literal affine
cuts. Equal realized cut patterns give exactly the same valid-route list
and the same height branch. Consequently the unchanged actual global field
has one common polynomial coordinate Lipschitz bound on every realized
pattern. Continuity, proved separately from stable route coverage, is the
remaining hypothesis of the generic rational finite-selector gluing lemma.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace GlobalPatternBound

open AffineNeighborhoods RationalHyperplaneGluing

/-- Equal actual test patterns imply equality of each tested predicate. -/
theorem predicate_eq_of_pattern {D : ℕ} (cuts : List (Cut D)) (x y : Fin D → ℚ)
    (hPattern : FiniteAffineGluing.pattern cuts x = FiniteAffineGluing.pattern cuts y)
    (cut : Cut D) (hMember : cut ∈ cuts) : (cut.eval x ≤ 0 ↔ cut.eval y ≤ 0) := by
  induction cuts with
  | nil => simp at hMember
  | cons head tail ih =>
      have hCons : decide (head.eval x ≤ 0) :: FiniteAffineGluing.pattern tail x =
          decide (head.eval y ≤ 0) :: FiniteAffineGluing.pattern tail y := hPattern
      have hHead := (List.cons.inj hCons).1
      have hTail := (List.cons.inj hCons).2
      rcases List.mem_cons.mp hMember with hSame | hRest
      · subst cut
        constructor
        · intro hx
          have hTrue : decide (head.eval x ≤ 0) = true := by simpa using hx
          exact of_decide_eq_true (hHead.symm.trans hTrue)
        · intro hy
          have hTrue : decide (head.eval y ≤ 0) = true := by simpa using hy
          exact of_decide_eq_true (hHead.trans hTrue)
      · exact ih hTail hRest

/-- A closed formula's truth is determined by its actual affine atoms. -/
theorem closedFormula_eq_of_pattern {D : ℕ} (formula : ClosedFormula D)
    (cuts : List (Cut D)) (x y : Fin D → ℚ)
    (hAtoms : ∀ cut ∈ formula.atoms, cut ∈ cuts)
    (hPattern : FiniteAffineGluing.pattern cuts x = FiniteAffineGluing.pattern cuts y) :
    formula.Holds x ↔ formula.Holds y := by
  induction formula with
  | truth => rfl
  | falsity => rfl
  | atom cut => exact predicate_eq_of_pattern cuts x y hPattern cut (hAtoms cut (by simp [ClosedFormula.atoms]))
  | conj p q hp hq =>
      exact and_congr (hp (by intro cut hc; exact hAtoms cut (by simp [ClosedFormula.atoms, hc])))
        (hq (by intro cut hc; exact hAtoms cut (by simp [ClosedFormula.atoms, hc])))
  | disj p q hp hq =>
      exact or_congr (hp (by intro cut hc; exact hAtoms cut (by simp [ClosedFormula.atoms, hc])))
        (hq (by intro cut hc; exact hAtoms cut (by simp [ClosedFormula.atoms, hc])))

/-- The affine height comparison used by the literal global evaluator. -/
def heightCut {N : ℕ} (H : ℚ) : Cut (3 * N + 1) :=
  AffineTubeTests.sub (AffineTubeTests.coordinate 0) (AffineTubeTests.constant (SourcePatchedGlobalField.entranceCut H))

@[simp] theorem heightCut_eval {N : ℕ} (H : ℚ) (x : Fin (3 * N + 1) → ℚ) :
    (heightCut H).eval x = x 0 - SourcePatchedGlobalField.entranceCut H := by simp [heightCut]

/-- Mathematical finite route list only; it is never emitted by the source
compiler and contributes nothing to its time or gate-count bounds. -/
noncomputable def routes (N : ℕ) : List (FiniteLocalRoutes.Route N) := by
  classical
  exact (Finset.univ : Finset (FiniteLocalRoutes.Route N)).toList

noncomputable def cuts {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N) (H h : ℚ) : List (Cut (3 * N + 1)) :=
  heightCut H :: (routes N).flatMap (fun route => (ClosedRouteRegions.route E route H h).atoms)

theorem route_atoms_mem {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N) (H h : ℚ)
    (route : FiniteLocalRoutes.Route N) (cut : Cut (3 * N + 1))
    (hMember : cut ∈ (ClosedRouteRegions.route E route H h).atoms) : cut ∈ cuts E H h := by
  classical
  simp only [cuts, List.mem_cons]
  apply Or.inr
  apply List.mem_flatMap.mpr
  exact ⟨route, by simp [routes], hMember⟩

/-- Equal realized patterns give exactly the same literal static list. -/
theorem globalValid_eq_of_pattern {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (H h : ℚ) (hWidth : 2 * H ≤ 1) (x y : Fin (3 * N + 1) → ℚ)
    (hPattern : FiniteAffineGluing.pattern (cuts E H h) x = FiniteAffineGluing.pattern (cuts E H h) y) :
    AffineSelectorModel.globalValid E x H h = AffineSelectorModel.globalValid E y H h := by
  classical
  have hMember : ∀ route : FiniteLocalRoutes.Route N,
      route ∈ AffineSelectorModel.globalValid E x H h ↔ route ∈ AffineSelectorModel.globalValid E y H h := by
    intro route
    rw [← ClosedRouteRegions.route_holds E route H h hWidth,
      ← ClosedRouteRegions.route_holds E route H h hWidth]
    exact closedFormula_eq_of_pattern (ClosedRouteRegions.route E route H h) (cuts E H h) x y
      (route_atoms_mem E H h route) hPattern
  unfold AffineSelectorModel.globalValid
  congr 1
  funext route
  apply Bool.decide_congr
  simpa [AffineSelectorModel.globalValid] using hMember route

/-- Common whole-cube leaf constant for the actual lower and upper branches. -/
def constant (N : ℕ) (H h : ℚ) : ℚ := JoinedSourceChart.constant N H h

theorem constant_nonnegative (N : ℕ) (H h : ℚ) (hPositive : 0 < h) :
    0 ≤ constant N H h := by
  have hB := (StraightCapLipschitz.rawBound_positive N).le
  have hSpeed := EntranceBoundaryPatch.heightSpeed_lower N
  apply (show 0 ≤ BoundaryPatchLipschitz.fieldConstant N h from ?_).trans (le_max_left _ _)
  dsimp [BoundaryPatchLipschitz.fieldConstant, BoundaryPatchLipschitz.profileConstant,
    BoundaryPatchLipschitz.rawBound, ThreeShellBounds.polynomialLipschitzConstant]
  positivity

/-- The exact global field has the common leaf bound whenever its actual
finite affine pattern agrees at the two rational queries. -/
theorem field_close_of_pattern {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1)
    (hPattern : FiniteAffineGluing.pattern (cuts E H h) x = FiniteAffineGluing.pattern (cuts E H h) y)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |SourcePatchedGlobalField.field E x H h i - SourcePatchedGlobalField.field E y H h i| ≤ constant N H h * δ := by
  have hHeight : (x 0 ≤ SourcePatchedGlobalField.entranceCut H ↔ y 0 ≤ SourcePatchedGlobalField.entranceCut H) := by
    simpa only [heightCut_eval, sub_nonpos] using predicate_eq_of_pattern (cuts E H h) x y hPattern (heightCut H) (by simp [cuts])
  by_cases hLower : x 0 ≤ SourcePatchedGlobalField.entranceCut H
  · rw [SourcePatchedGlobalField.field, if_pos hLower, SourcePatchedGlobalField.field, if_pos (hHeight.mp hLower)]
    exact (BoundaryPatchLipschitz.field_close E.source x y hx hy h δ hPositive hδ hClose i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
  · have hUpperY : ¬ y 0 ≤ SourcePatchedGlobalField.entranceCut H := fun h => hLower (hHeight.mpr h)
    rw [SourcePatchedGlobalField.field, if_neg hLower, SourcePatchedGlobalField.field, if_neg hUpperY,
      AffineSelectorModel.upperField_eq_static E x H h hPositive hGap hWidth hRadius hLocalWidth,
      AffineSelectorModel.upperField_eq_static E y H h hPositive hGap hWidth hRadius hLocalWidth]
    have hList := globalValid_eq_of_pattern E H h hWidth x y hPattern
    cases hAtX : AffineSelectorModel.globalValid E x H h with
    | nil =>
        have hAtY : AffineSelectorModel.globalValid E y H h = [] := hList.symm.trans hAtX
        simp only [hAtX, hAtY, AffineSelectorModel.firstValue, sub_self, abs_zero]
        exact mul_nonneg (constant_nonnegative N H h hPositive) hδ
    | cons route rest =>
        have hAtY : AffineSelectorModel.globalValid E y H h = route :: rest := hList.symm.trans hAtX
        have hMem : route ∈ AffineSelectorModel.globalValid E x H h := by simp [hAtX]
        have hEdge : IsEdge E.predecessor E.successor route.1.1 route.1.2 := by
          have h := hMem
          simp only [AffineSelectorModel.globalValid, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
            true_and, decide_eq_true_eq] at h
          exact h.1
        simp only [hAtX, hAtY, AffineSelectorModel.firstValue, AffineSelectorModel.values]
        exact (WholePatchedPhaseLipschitz.phaseField_close E route.1.1 route.1.2 hEdge route.2 x y hx hy
          H h δ hPositive hGap hWidth hδ hClose i).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

end GlobalPatternBound
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
