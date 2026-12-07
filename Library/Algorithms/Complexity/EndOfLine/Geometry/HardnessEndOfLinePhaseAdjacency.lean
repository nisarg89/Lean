import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineCornerInterfaces
import Mathlib.Tactic

/-!
# Executable predecessor and successor phases of the retained graph

The two bends of an edge and the bend at a balanced graph node are treated
uniformly. The only absent phase neighbors are genuine graph endpoints.
Every returned neighbor is a retained edge, moves a different binary
block, and has exactly the same endpoint as the current phase. These are
literal pointer tests, not a caller-supplied path decomposition.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PhaseAdjacency

abbrev Route := FiniteLocalRoutes.Route

/-- The actual common graph-node position, including its height. -/
def vertex {N : ℕ} (u : Fin N → Bool) : Fin (3 * N + 1) → ℚ :=
  SegmentField.flatten (SourceCollar.entrance u (3 / 4))

@[simp] theorem first_start {N : ℕ} (u v : Fin N → Bool) :
    SegmentField.start u v .first = vertex u := by
  rw [SegmentField.start, ← SourceCollar.entrance_top_eq_first_start]
  rfl

@[simp] theorem last_finish {N : ℕ} (u v : Fin N → Bool) :
    SegmentField.finish u v .last = vertex v := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · rfl
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change RationalTube.point u v .last 1 coordinate.1 coordinate.2 =
      RationalTube.bit (v coordinate.2)
    rcases coordinate with ⟨block, i⟩
    fin_cases block <;>
      simp [RationalTube.point, RationalTube.interpolateBit] <;> rfl

@[simp] theorem first_finish_middle_start {N : ℕ} (u v : Fin N → Bool) :
    SegmentField.finish u v .first = SegmentField.start u v .middle := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · rfl
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change RationalTube.point u v .first 1 coordinate.1 coordinate.2 =
      RationalTube.point u v .middle 0 coordinate.1 coordinate.2
    rcases coordinate with ⟨block, i⟩
    fin_cases block <;> simp [RationalTube.point, RationalTube.interpolateBit]

@[simp] theorem middle_finish_last_start {N : ℕ} (u v : Fin N → Bool) :
    SegmentField.finish u v .middle = SegmentField.start u v .last := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · rfl
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change RationalTube.point u v .middle 1 coordinate.1 coordinate.2 =
      RationalTube.point u v .last 0 coordinate.1 coordinate.2
    rcases coordinate with ⟨block, i⟩
    fin_cases block <;> simp [RationalTube.point, RationalTube.interpolateBit]

/-- Every affine point of the actual flattened phase has precisely the
original rational three-block coordinates, including parameters outside
[0,1] used while tapering endpoints. -/
theorem point_coordinate {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (t : ℚ)
    (block : Fin 3) (i : Fin N) :
    OrthogonalProjection.point (SegmentField.start u v phase) (SegmentField.finish u v phase) t
      (SegmentField.coordinateIndex (some (block, i))) = RationalTube.point u v phase t block i := by
  simp only [OrthogonalProjection.point, OrthogonalProjection.difference,
    SegmentField.start, SegmentField.finish, SegmentField.flatten_coordinate,
    SourceCollar.raisedEdge]
  cases phase <;> fin_cases block
  all_goals
    first
    | change RationalTube.bit (u i) +
        t * (RationalTube.bit (u i) - RationalTube.bit (u i)) =
          RationalTube.bit (u i)
      ring
    | change RationalTube.bit (v i) +
        t * (RationalTube.bit (v i) - RationalTube.bit (v i)) =
          RationalTube.bit (v i)
      ring
    | change RationalTube.interpolateBit (u i) (v i) 0 +
        t * (RationalTube.interpolateBit (u i) (v i) 1 -
          RationalTube.interpolateBit (u i) (v i) 0) =
          RationalTube.interpolateBit (u i) (v i) t
      dsimp [RationalTube.interpolateBit]
      ring

/-- Start neighbor: test a predecessor pointer only for the first phase. -/
def previous {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) : Phase → Option (Route N)
  | .first => if RoutedEndpoints.HasIncoming P S u then some ((P u, u), .last) else none
  | .middle => some ((u, v), .first)
  | .last => some ((u, v), .middle)

/-- Finish neighbor: test a successor pointer only for the last phase. -/
def next {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) : Phase → Option (Route N)
  | .first => some ((u, v), .middle)
  | .middle => some ((u, v), .last)
  | .last => if RoutedEndpoints.HasOutgoing P S v then some ((v, S v), .first) else none

/-- A returned predecessor has every concrete corner property needed by
its actual rational field routine. -/
theorem previous_spec {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase) (route : Route N)
    (h : previous P S u v phase = some route) :
    IsEdge P S route.1.1 route.1.2 ∧
      RationalTube.movingBlock route.2 ≠ RationalTube.movingBlock phase ∧
      SegmentField.finish route.1.1 route.1.2 route.2 = SegmentField.start u v phase := by
  cases phase with
  | first =>
      by_cases hIn : RoutedEndpoints.HasIncoming P S u
      · simp only [previous, if_pos hIn, Option.some.injEq] at h
        subst route
        exact ⟨hIn, by change (0 : Fin 3) ≠ 2; decide, by simp⟩
      · simp [previous, hIn] at h
  | middle =>
      simp only [previous, Option.some.injEq] at h
      subst route
      exact ⟨hEdge, by change (2 : Fin 3) ≠ 1; decide,
        first_finish_middle_start u v⟩
  | last =>
      simp only [previous, Option.some.injEq] at h
      subst route
      exact ⟨hEdge, by change (1 : Fin 3) ≠ 0; decide,
        middle_finish_last_start u v⟩

/-- A returned successor satisfies the analogous exact shared-endpoint
and disjoint-moving-block facts. -/
theorem next_spec {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase) (route : Route N)
    (h : next P S u v phase = some route) :
    IsEdge P S route.1.1 route.1.2 ∧
      RationalTube.movingBlock phase ≠ RationalTube.movingBlock route.2 ∧
      SegmentField.finish u v phase = SegmentField.start route.1.1 route.1.2 route.2 := by
  cases phase with
  | first =>
      simp only [next, Option.some.injEq] at h
      subst route
      exact ⟨hEdge, by change (2 : Fin 3) ≠ 1; decide,
        first_finish_middle_start u v⟩
  | middle =>
      simp only [next, Option.some.injEq] at h
      subst route
      exact ⟨hEdge, by change (1 : Fin 3) ≠ 0; decide,
        middle_finish_last_start u v⟩
  | last =>
      by_cases hOut : RoutedEndpoints.HasOutgoing P S v
      · simp only [next, if_pos hOut, Option.some.injEq] at h
        subst route
        exact ⟨hOut, by change (0 : Fin 3) ≠ 2; decide, by simp⟩
      · simp [next, hOut] at h

/-- Missing a start neighbor can happen only at an active source node. -/
theorem previous_none_iff {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) :
    previous P S u v phase = none ↔
      phase = .first ∧ ¬ RoutedEndpoints.HasIncoming P S u := by
  cases phase <;> simp [previous]

/-- Missing a finish neighbor can happen only at an active sink node. -/
theorem next_none_iff {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) :
    next P S u v phase = none ↔
      phase = .last ∧ ¬ RoutedEndpoints.HasOutgoing P S v := by
  cases phase <;> simp [next]

/-- A retained edge supplies the active half of both endpoint tests. -/
theorem outgoing_of_edge {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) : RoutedEndpoints.HasOutgoing P S u := by
  unfold RoutedEndpoints.HasOutgoing
  simpa only [hEdge.1] using hEdge

theorem incoming_of_edge {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) : RoutedEndpoints.HasIncoming P S v := by
  unfold RoutedEndpoints.HasIncoming
  simpa only [hEdge.2.1] using hEdge

/-- A missing neighbor produces a genuine endpoint of the retained graph;
self-loop suppression and inconsistent pointers are already covered. -/
theorem previous_none_endpoint {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (h : previous P S u v phase = none) : RoutedEndpoints.IsEndpoint P S u :=
  Or.inr ⟨outgoing_of_edge P S u v hEdge, ((previous_none_iff P S u v phase).mp h).2⟩

theorem next_none_endpoint {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (h : next P S u v phase = none) : RoutedEndpoints.IsEndpoint P S v :=
  Or.inl ⟨incoming_of_edge P S u v hEdge, ((next_none_iff P S u v phase).mp h).2⟩

#print axioms last_finish
#print axioms point_coordinate
#print axioms previous_spec
#print axioms next_spec

end PhaseAdjacency
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
