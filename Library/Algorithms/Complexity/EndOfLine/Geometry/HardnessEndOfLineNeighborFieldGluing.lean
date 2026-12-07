import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalFieldCandidate
import Mathlib.Tactic

/-!
# Inverse phase neighbors and exact agreement across an actual bend

The retained predecessor/successor pointers make the computed phase
neighbors inverse. The incoming phase's finish routine and outgoing
phase's start routine are therefore literally the same corner formula.
The full cut-plane identities extend this agreement to the closed corner
slabs. These are concrete compatibility facts for the global assembly;
localization of every simultaneously active pair is a separate step.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace NeighborFieldGluing

/-- Successor and predecessor phase lookup are inverse on every retained
phase, including graph-node bends rather than only same-edge bends. -/
theorem previous_of_next {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (route : FiniteLocalRoutes.Route N) (hNext : PhaseAdjacency.next P S u v phase = some route) :
    PhaseAdjacency.previous P S route.1.1 route.1.2 route.2 = some ((u, v), phase) := by
  cases phase with
  | first =>
      simp only [PhaseAdjacency.next, Option.some.injEq] at hNext
      subst route
      rfl
  | middle =>
      simp only [PhaseAdjacency.next, Option.some.injEq] at hNext
      subst route
      rfl
  | last =>
      by_cases hOut : RoutedEndpoints.HasOutgoing P S v
      · simp only [PhaseAdjacency.next, if_pos hOut, Option.some.injEq] at hNext
        subst route
        have hIn := PhaseAdjacency.incoming_of_edge P S u v hEdge
        simp [PhaseAdjacency.previous, hIn, hEdge.2.1]
      · simp [PhaseAdjacency.next, hOut] at hNext

theorem next_of_previous {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (route : FiniteLocalRoutes.Route N) (hPrevious : PhaseAdjacency.previous P S u v phase = some route) :
    PhaseAdjacency.next P S route.1.1 route.1.2 route.2 = some ((u, v), phase) := by
  cases phase with
  | first =>
      by_cases hIn : RoutedEndpoints.HasIncoming P S u
      · simp only [PhaseAdjacency.previous, if_pos hIn, Option.some.injEq] at hPrevious
        subst route
        have hOut := PhaseAdjacency.outgoing_of_edge P S u v hEdge
        simp [PhaseAdjacency.next, hOut, hEdge.1]
      · simp [PhaseAdjacency.previous, hIn] at hPrevious
  | middle =>
      simp only [PhaseAdjacency.previous, Option.some.injEq] at hPrevious
      subst route
      rfl
  | last =>
      simp only [PhaseAdjacency.previous, Option.some.injEq] at hPrevious
      subst route
      rfl

/-- The two independently computed incident routines are exactly the
same full rational corner field, with no geometric approximation. -/
theorem finishRoutine_eq_neighbor_start {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    RoutedPhaseField.finishRoutine P S u v phase x H h =
      RoutedPhaseField.startRoutine P S route.1.1 route.1.2 route.2 x H h := by
  have hPrevious := previous_of_next P S u v hEdge phase route hNext
  have hVertex := (PhaseAdjacency.next_spec P S u v hEdge phase route hNext).2.2
  rw [RoutedPhaseField.finishRoutine, hNext, RoutedPhaseField.startRoutine, hPrevious, hVertex]

/-- On the closed start slab the complete phase routine agrees with its
start corner/cap, including the exact cut plane. -/
theorem field_eq_start_on_closed_slab {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hParameter : RoutedPhaseField.parameter u v phase x ≤ H) :
    RoutedPhaseField.field P S u v phase x H h = RoutedPhaseField.startRoutine P S u v phase x H h := by
  by_cases hStrict : RoutedPhaseField.parameter u v phase x < H
  · simp [RoutedPhaseField.field, hStrict]
  · have hEq : RoutedPhaseField.parameter u v phase x = H := le_antisymm hParameter (le_of_not_gt hStrict)
    have hNotFinish : ¬ 1 - H < RoutedPhaseField.parameter u v phase x := by rw [hEq]; linarith
    rw [RoutedPhaseField.field, if_neg hStrict, if_neg hNotFinish]
    exact (RoutedPhaseField.startRoutine_on_cut P S u v hEdge phase x H h hPositive hGap hEq).symm

/-- The corresponding complete finish-slab equality includes its cut
plane and uses the actual endpoint guard proofs. -/
theorem field_eq_finish_on_closed_slab {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hParameter : 1 - H ≤ RoutedPhaseField.parameter u v phase x) :
    RoutedPhaseField.field P S u v phase x H h = RoutedPhaseField.finishRoutine P S u v phase x H h := by
  have hNotStart : ¬ RoutedPhaseField.parameter u v phase x < H := by linarith
  by_cases hStrict : 1 - H < RoutedPhaseField.parameter u v phase x
  · simp [RoutedPhaseField.field, hNotStart, hStrict]
  · have hEq : RoutedPhaseField.parameter u v phase x = 1 - H := le_antisymm (le_of_not_gt hStrict) hParameter
    rw [RoutedPhaseField.field, if_neg hNotStart, if_neg hStrict]
    exact (RoutedPhaseField.finishRoutine_on_cut P S u v hEdge phase x H h hPositive hGap hEq).symm

/-- Both full piecewise phase routines agree throughout their common
closed corner slabs. This includes every actual same-edge or graph-node
bend, because the neighbors and the common endpoint are computed above. -/
theorem adjacent_fields_agree {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h)
    (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hIncomingSlab : 1 - H ≤ RoutedPhaseField.parameter u v phase x)
    (hOutgoingSlab : RoutedPhaseField.parameter route.1.1 route.1.2 route.2 x ≤ H) :
    RoutedPhaseField.field P S u v phase x H h =
      RoutedPhaseField.field P S route.1.1 route.1.2 route.2 x H h := by
  have hEdge' := (PhaseAdjacency.next_spec P S u v hEdge phase route hNext).1
  rw [field_eq_finish_on_closed_slab P S u v hEdge phase x H h hPositive hGap hWidth hIncomingSlab,
    field_eq_start_on_closed_slab P S route.1.1 route.1.2 hEdge' route.2 x H h hPositive hGap hWidth hOutgoingSlab]
  exact finishRoutine_eq_neighbor_start P S u v hEdge phase route hNext x H h

end NeighborFieldGluing
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
