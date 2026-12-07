import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineCandidateCompatibility
import Mathlib.Tactic

/-!
# A proof-only selector model with no field-value equality tests

All successful in-piece candidates have exactly the same vector value:
if either is nondefault use the geometric compatibility proof; otherwise
both equal the default. The literal implementation may therefore remove
its nondefault filter without changing its selected value. We also expose
a static finite enumeration model over all retained routes, with identical
membership and identical selected value. This exponentially indexed object
is used only to prove the finite affine-selector bound; the implemented
source evaluator still uses the original constant-size six-route search.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace AffineSelectorModel

/-- First vector value, with the fixed default for an empty candidate list. -/
def firstValue {α : Type} {D : ℕ} (values : α → Fin D → ℚ) (default : Fin D → ℚ) : List α → Fin D → ℚ
  | [] => default
  | a :: _ => values a

/-- A list of equal candidate values is unchanged by discarding default
values, including the all-default and empty cases. -/
theorem firstValue_filter_nondefault {α : Type} {D : ℕ}
    (values : α → Fin D → ℚ) (default : Fin D → ℚ) (xs : List α)
    (hCommon : ∀ a ∈ xs, ∀ b ∈ xs, values a = values b) :
    firstValue values default (xs.filter (fun a => decide (values a ≠ default))) = firstValue values default xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      by_cases hA : values a = default
      · have hAll : ∀ b ∈ rest, values b = default := by
          intro b hb
          exact (hCommon b (by simp [hb]) a (by simp)).trans hA
        have hFilter : rest.filter (fun b => decide (values b ≠ default)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          simp [hAll b hb]
        have hHead : decide (values a ≠ default) = false := by simp [hA]
        rw [List.filter_cons, hHead]
        change firstValue values default (rest.filter (fun b => decide (values b ≠ default))) = values a
        rw [hFilter]
        exact hA.symm
      · simp [firstValue, hA]

/-- Equal membership and a common value make enumeration order irrelevant. -/
theorem firstValue_eq_of_same_members {α : Type} {D : ℕ}
    (values : α → Fin D → ℚ) (default : Fin D → ℚ) (xs ys : List α)
    (hMembers : ∀ a, a ∈ xs ↔ a ∈ ys)
    (hCommon : ∀ a ∈ xs, ∀ b ∈ xs, values a = values b) :
    firstValue values default xs = firstValue values default ys := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons b tail =>
          have h := (hMembers b).mpr (by simp)
          simp at h
  | cons a rest =>
      cases ys with
      | nil =>
          have h := (hMembers a).mp (by simp)
          simp at h
      | cons b tail =>
          exact hCommon a (by simp) b ((hMembers b).mpr (by simp))

/-- The actual search, with only the literal affine piece predicate. -/
def localValid {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : List (FiniteLocalRoutes.Route N) :=
  (FiniteLocalRoutes.search E.predecessor E.successor (EndpointCaps.body x) (FeatureSupport.radius H h)).filter
    (fun route => decide (FeatureSupport.inPiece E.predecessor E.successor route.1.1 route.1.2 route.2 x H))

def values {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (route : FiniteLocalRoutes.Route N) : Fin (3 * N + 1) → ℚ :=
  SourcePatchedGlobalField.phaseField E route.1.1 route.1.2 route.2 x H h

/-- All pure valid candidates have a common value, including candidates
whose entire vector is the default. -/
theorem localValid_common {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1) :
    ∀ a ∈ localValid E x H h, ∀ b ∈ localValid E x H h, values E x H h a = values E x H h b := by
  intro a ha b hb
  rcases a with ⟨⟨u, v⟩, phase⟩
  rcases b with ⟨⟨u', v'⟩, phase'⟩
  have hSearch := (List.mem_filter.mp ha).1
  have hSearch' := (List.mem_filter.mp hb).1
  have hPiece : FeatureSupport.inPiece E.predecessor E.successor u v phase x H := of_decide_eq_true (List.mem_filter.mp ha).2
  have hPiece' : FeatureSupport.inPiece E.predecessor E.successor u' v' phase' x H := of_decide_eq_true (List.mem_filter.mp hb).2
  by_cases hA : values E x H h ((u, v), phase) = SegmentField.defaultVector N
  · by_cases hB : values E x H h ((u', v'), phase') = SegmentField.defaultVector N
    · exact hA.trans hB.symm
    · exact CandidateCompatibility.patched_candidates_agree E x u v u' v' phase phase' H h hPositive hGap hWidth
        hRadius hLocalWidth hSearch hSearch' hPiece hPiece' (Or.inr hB)
  · exact CandidateCompatibility.patched_candidates_agree E x u v u' v' phase phase' H h hPositive hGap hWidth
      hRadius hLocalWidth hSearch hSearch' hPiece hPiece' (Or.inl hA)

/-- Exact equality of the actual active list with the optimized pure list. -/
theorem activeRoutes_eq_filter {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    SourcePatchedGlobalField.activeRoutes E x H h =
      (localValid E x H h).filter (fun route => decide (values E x H h route ≠ SegmentField.defaultVector N)) := by
  simp only [SourcePatchedGlobalField.activeRoutes, localValid, List.filter_filter]
  congr 1
  funext route
  by_cases hPiece : FeatureSupport.inPiece E.predecessor E.successor route.1.1 route.1.2 route.2 x H <;>
    by_cases hValue : SourcePatchedGlobalField.phaseField E route.1.1 route.1.2 route.2 x H h =
        SegmentField.defaultVector N <;>
    simp [SourcePatchedGlobalField.active, values, hPiece, hValue]

/-- The nonaffine vector-equality filter is purely an implementation
optimization and can be removed in the mathematical selector proof. -/
theorem upperField_eq_pure {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1) :
    SourcePatchedGlobalField.upperField E x H h = firstValue (values E x H h) (SegmentField.defaultVector N) (localValid E x H h) := by
  have hImplementation : SourcePatchedGlobalField.upperField E x H h =
      firstValue (values E x H h) (SegmentField.defaultVector N) (SourcePatchedGlobalField.activeRoutes E x H h) := by
    unfold SourcePatchedGlobalField.upperField
    cases hList : SourcePatchedGlobalField.activeRoutes E x H h <;> rfl
  rw [hImplementation, activeRoutes_eq_filter]
  exact firstValue_filter_nondefault _ _ _ (localValid_common E x H h hPositive hGap hWidth hRadius hLocalWidth)

/-- Proof-only static enumeration. Its potentially exponential size is
not used by the evaluator or any source/runtime polynomial bound. -/
noncomputable def globalValid {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : List (FiniteLocalRoutes.Route N) := by
  classical
  exact (Finset.univ : Finset (FiniteLocalRoutes.Route N)).toList.filter (fun route => decide
    (IsEdge E.predecessor E.successor route.1.1 route.1.2 ∧
      RationalTube.Fits (EndpointCaps.body x) route.1.1 route.1.2 route.2 (FeatureSupport.radius H h) ∧
      FeatureSupport.inPiece E.predecessor E.successor route.1.1 route.1.2 route.2 x H))

/-- The static mathematical route list and the constant-search list have
exactly the same valid elements, despite their different order. -/
theorem globalValid_same_members {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hRadius : FeatureSupport.radius H h < 1 / 4)
    (route : FiniteLocalRoutes.Route N) : route ∈ localValid E x H h ↔ route ∈ globalValid E x H h := by
  classical
  rcases route with ⟨⟨u, v⟩, phase⟩
  simp only [localValid, globalValid, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hSearch, hPiece⟩
    obtain ⟨_, hEdge, t, ht0, ht1, hTube⟩ := (FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u v phase _).mp hSearch
    exact ⟨hEdge, (RationalTube.fits_iff _ _ _ _ _).mpr ⟨t, ht0, ht1, hTube⟩, hPiece⟩
  · rintro ⟨hEdge, hFits, hPiece⟩
    obtain ⟨t, ht0, ht1, hTube⟩ := (RationalTube.fits_iff _ _ _ _ _).mp hFits
    exact ⟨FiniteLocalRoutes.search_complete E.predecessor E.successor (EndpointCaps.body x) u v hEdge phase
      _ t hRadius ht0 ht1 hTube, hPiece⟩

/-- Exact static finite-selector normal form of the actual upper field.
Its leaves are the globally Lipschitz actual phase templates; its remaining
membership tests depend only on finitely many affine rational comparisons. -/
theorem upperField_eq_static {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hLocalWidth : H + 2 * FeatureSupport.radius H h < 1) :
    SourcePatchedGlobalField.upperField E x H h = firstValue (values E x H h) (SegmentField.defaultVector N) (globalValid E x H h) := by
  rw [upperField_eq_pure E x H h hPositive hGap hWidth hRadius hLocalWidth]
  exact firstValue_eq_of_same_members _ _ _ _ (globalValid_same_members E x H h hRadius)
    (localValid_common E x H h hPositive hGap hWidth hRadius hLocalWidth)

end AffineSelectorModel
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
