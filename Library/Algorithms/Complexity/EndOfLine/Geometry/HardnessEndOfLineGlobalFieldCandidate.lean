import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFeatureSupport
import Mathlib.Tactic

/-!
# A literal constant-search global candidate and its exact zero semantics

The list of active retained phase pieces is computed from the six-route
search at radius H/2+3h. The global-to-local support theorem proves that
this list omits no nondefault actual phase piece anywhere in the graph.
Its deterministic first entry supplies a completely specified rational
candidate field. Every approximate zero of this actual candidate decodes
an End-of-Line solution or the distinguished source itself.

Two genuinely separate geometric stages remain: the known-source boundary
entrance must remove the source exception, and compatibility of overlapping
active pieces must establish a Lipschitz global field. No continuity,
Lipschitz, boundary, or full source-hardness theorem is asserted here.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace GlobalFieldCandidate

open ThreeShellField

/-- The extra finite tests for an already retained nearby route. -/
def active {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (route : FiniteLocalRoutes.Route N) : Bool :=
  decide (FeatureSupport.inPiece P S route.1.1 route.1.2 route.2 x H ∧
    RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h ≠ SegmentField.defaultVector N)

/-- Actual local feature enumeration: two source-pointer evaluations,
six exact tube tests, and the literal wedge/default tests above. -/
def activeRoutes {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : List (FiniteLocalRoutes.Route N) :=
  (FiniteLocalRoutes.search P S (EndpointCaps.body x) (FeatureSupport.radius H h)).filter
    (active P S x H h)

theorem activeRoutes_length_le {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : (activeRoutes P S x H h).length ≤ 6 :=
  (List.length_filter_le _ _).trans (FiniteLocalRoutes.search_length_le _ _ _ _)

/-- Exact membership specification for the computed active list. -/
theorem mem_activeRoutes_iff {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (u v : Fin N → Bool) (phase : Phase) (H h : ℚ) :
    ((u, v), phase) ∈ activeRoutes P S x H h ↔
      ((u, v), phase) ∈ FiniteLocalRoutes.search P S (EndpointCaps.body x) (FeatureSupport.radius H h) ∧
        FeatureSupport.inPiece P S u v phase x H ∧
        RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N := by
  simp only [activeRoutes, List.mem_filter, active, decide_eq_true_eq]

/-- Every actual nondefault retained piece in the entire graph is in the
computed list, without a bound depending on the number of graph vertices. -/
theorem all_active_found {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hRadius : FeatureSupport.radius H h < 1 / 4)
    (hPiece : FeatureSupport.inPiece P S u v phase x H)
    (hActive : RoutedPhaseField.field P S u v phase x H h ≠ SegmentField.defaultVector N) :
    ((u, v), phase) ∈ activeRoutes P S x H h := by
  exact (mem_activeRoutes_iff P S x u v phase H h).mpr
    ⟨FeatureSupport.active_route_mem_search P S u v hEdge phase x H h hH hPositive hRadius hPiece hActive,
      hPiece, hActive⟩

/-- A literal deterministic global rational candidate, including all
queries outside the cube and all inconsistent source pointer data. -/
def field {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  match activeRoutes P S x H h with
  | [] => SegmentField.defaultVector N
  | route :: _ => RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h

/-- A nondefault global value comes from a literal accepted route and
its actual computed local routine. -/
theorem nondefault_selected {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hActive : field P S x H h ≠ SegmentField.defaultVector N) :
    ∃ u v phase, ((u, v), phase) ∈ activeRoutes P S x H h ∧
      field P S x H h = RoutedPhaseField.field P S u v phase x H h := by
  cases hList : activeRoutes P S x H h with
  | nil => simp [field, hList] at hActive
  | cons route rest =>
      rcases route with ⟨⟨u, v⟩, phase⟩
      exact ⟨u, v, phase, by simp [hList], by simp [field, hList]⟩

/-- The only non-solution endpoint exception is decoded literally as the
known source, not as some unspecified nearby node. -/
theorem known_source_cap_decodes {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor E.source v)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hStart : RoutedPhaseField.parameter E.source v .first x < H)
    (hSmall : ∀ i, |RoutedPhaseField.field E.predecessor E.successor E.source v .first x H h i| ≤ ε) :
    RoutedEndpoints.decodeNode (EndpointCaps.body x) = E.source := by
  have hNoIn := RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred
  have hField : RoutedPhaseField.field E.predecessor E.successor E.source v .first x H h =
      EndpointCaps.startField E.source v .first x H h := by
    simp [RoutedPhaseField.field, hStart, RoutedPhaseField.startRoutine, PhaseAdjacency.previous, hNoIn]
  rw [hField] at hSmall
  have hBox := EndpointCaps.startField_vertexTube E.source v hEdge.2.2 x H h ε
    (by linarith) hPositive hε hAccuracy hSmall
  exact RationalJunctions.rounded_vertex (EndpointCaps.body x) E.source _ hRadius hBox 0

/-- Exact global approximate-zero semantics of this computed candidate.
The source exception is retained explicitly until its boundary patch is
written. There is no missing endpoint decoder or local-field constructor
premise in this theorem. -/
theorem approximate_zero_solution_or_source {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : FeatureSupport.radius H h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |field E.predecessor E.successor x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) ∨
      RoutedEndpoints.decodeNode (EndpointCaps.body x) = E.source := by
  have hNotDefault : field E.predecessor E.successor x H h ≠ SegmentField.defaultVector N := by
    intro hSame
    rw [hSame] at hSmall
    apply EndpointCaps.not_small_of_lower _ ε hε hAccuracy _ hSmall
    rw [SegmentField.default_squareNorm]
    norm_num
  obtain ⟨u, v, phase, hMember, hField⟩ := nondefault_selected _ _ x H h hNotDefault
  obtain ⟨hSearch, _, _⟩ := (mem_activeRoutes_iff _ _ x u v phase H h).mp hMember
  have hEdge := ((FiniteLocalRoutes.mem_search_iff _ _ (EndpointCaps.body x) u v phase _).mp hSearch).2.1
  rw [hField] at hSmall
  rcases RoutedPhaseField.field_approx_zero_solution_or_source E u v hEdge phase x H h ε
      hPositive hGap hRadius hε hAccuracy hSmall with hSolution | hSource
  · exact Or.inl hSolution
  · rcases hSource with ⟨rfl, rfl, hStart⟩
    exact Or.inr (known_source_cap_decodes E v hEdge x H h ε hPositive hGap hRadius hε hAccuracy hStart hSmall)

end GlobalFieldCandidate
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
