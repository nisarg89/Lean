import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineCornerInterfaceGuards
import Mathlib.Tactic

/-!
# A complete local field routine for every actual routed phase

The longitudinal parameter selects a start corner/cap, the straight
three-shell field, or a finish corner/cap. Neighbor records are computed
from the source pointers by PhaseAdjacency. Both cut hyperplanes agree
exactly. Every phase with both neighbors has uniform displacement; every
approximate zero of an arbitrary retained phase decodes a genuine
End-of-Line solution, except for the distinguished source cap that the
separate boundary entrance must replace. This file writes the concrete
phase routine rather than assuming a field constructor.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RoutedPhaseField

open ThreeShellField

/-- Actual longitudinal parameter of this phase's supporting line. -/
def parameter {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) : ℚ :=
  OrthogonalProjection.lineParameter (SegmentField.start u v phase) (SegmentField.finish u v phase) x

/-- The start routine uses either its computed actual incoming phase or
its literal endpoint cap. -/
def startRoutine {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  match PhaseAdjacency.previous P S u v phase with
  | none => EndpointCaps.startField u v phase x H h
  | some route => PhaseCornerField.field (SegmentField.start u v phase)
      route.1.1 route.1.2 u v route.2 phase x H h

/-- The finish routine uses the computed outgoing phase or the literal
sink cap. -/
def finishRoutine {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  match PhaseAdjacency.next P S u v phase with
  | none => EndpointCaps.finishField u v phase x H h
  | some route => PhaseCornerField.field (SegmentField.finish u v phase)
      u v route.1.1 route.1.2 phase route.2 x H h

/-- One concrete, total, finite rational local routine. The common cut
values proved below make the strict inequality conventions immaterial. -/
def field {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  let t := parameter u v phase x
  if t < H then startRoutine P S u v phase x H h
  else if 1 - H < t then finishRoutine P S u v phase x H h
  else PhaseCornerField.straightField u v phase x h

/-- Exact start cut handoff, after computing and checking the predecessor
rather than assuming any path-neighbor adapter. -/
theorem startRoutine_on_cut {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hParameter : parameter u v phase x = H) :
    startRoutine P S u v phase x H h = PhaseCornerField.straightField u v phase x h := by
  have hH : 0 < H := by linarith
  cases hPrevious : PhaseAdjacency.previous P S u v phase with
  | none =>
      rw [startRoutine, hPrevious]
      exact EndpointCaps.taper_inward _ _ H _ hH (le_of_eq hParameter.symm)
  | some route =>
      obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.previous_spec P S u v hEdge phase route hPrevious
      rw [startRoutine, hPrevious]
      apply CornerInterfaceGuards.outgoing_field_eq_straight route.1.1 route.1.2 u v
        hEdge'.2.2 route.2 phase hBlocks x H h hPositive hGap
      change H - parameter u v phase x = 0
      rw [hParameter, sub_self]

/-- Exact finish cut handoff for both an actual corner and a missing-
neighbor endpoint taper. -/
theorem finishRoutine_on_cut {N : ℕ} (P S : (Fin N → Bool) → (Fin N → Bool))
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hParameter : parameter u v phase x = 1 - H) :
    finishRoutine P S u v phase x H h = PhaseCornerField.straightField u v phase x h := by
  have hH : 0 < H := by linarith
  cases hNext : PhaseAdjacency.next P S u v phase with
  | none =>
      rw [finishRoutine, hNext]
      apply EndpointCaps.taper_inward _ _ H _ hH
      change H ≤ 1 - parameter u v phase x
      rw [hParameter]
      linarith
  | some route =>
      obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
      rw [finishRoutine, hNext]
      apply CornerInterfaceGuards.incoming_field_eq_straight u v route.1.1 route.1.2
        hEdge.2.2 hEdge'.2.2 phase route.2 hBlocks x H h hPositive hGap
      unfold RationalCornerCut.incomingOffset SegmentField.tangent
      rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hEdge.2.2 phase)]
      change parameter u v phase x - 1 + H = 0
      rw [hParameter]
      ring

/-- A present start neighbor supplies an actual nonzero corner field on
all inputs, even when its denominator guard fails. -/
theorem startRoutine_squareNorm_lower {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hPrevious : PhaseAdjacency.previous P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) :
    1 / 16 ≤ squareNorm (startRoutine P S u v phase x H h) := by
  obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.previous_spec P S u v hEdge phase route hPrevious
  rw [startRoutine, hPrevious]
  exact PhaseCornerField.field_squareNorm_lower _ route.1.1 route.1.2 u v hEdge'.2.2 hEdge.2.2
    route.2 phase hBlocks x H h hPositive hGap

theorem finishRoutine_squareNorm_lower {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (route : FiniteLocalRoutes.Route N)
    (hNext : PhaseAdjacency.next P S u v phase = some route)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) :
    1 / 16 ≤ squareNorm (finishRoutine P S u v phase x H h) := by
  obtain ⟨hEdge', hBlocks, _⟩ := PhaseAdjacency.next_spec P S u v hEdge phase route hNext
  rw [finishRoutine, hNext]
  exact PhaseCornerField.field_squareNorm_lower _ u v route.1.1 route.1.2 hEdge.2.2 hEdge'.2.2
    phase route.2 hBlocks x H h hPositive hGap

/-- Balanced phases, including both bends of every retained edge, have no
approximate zero anywhere in their actual piecewise local routine. -/
theorem field_squareNorm_lower_of_neighbors {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v : Fin N → Bool)
    (hEdge : IsEdge P S u v) (phase : Phase) (previous next : FiniteLocalRoutes.Route N)
    (hPrevious : PhaseAdjacency.previous P S u v phase = some previous)
    (hNext : PhaseAdjacency.next P S u v phase = some next)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) :
    1 / 16 ≤ squareNorm (field P S u v phase x H h) := by
  unfold field
  dsimp only
  split_ifs
  · exact startRoutine_squareNorm_lower P S u v hEdge phase previous hPrevious x H h hPositive hGap
  · exact finishRoutine_squareNorm_lower P S u v hEdge phase next hNext x H h hPositive hGap
  · exact PhaseCornerField.straightField_squareNorm_lower u v hEdge.2.2 phase x h hPositive

/-- An incoming retained edge can never enter the distinguished source of
an actual finite End-of-Line instance. -/
theorem target_ne_source {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) : v ≠ E.source := by
  intro hSource
  have hIn := PhaseAdjacency.incoming_of_edge E.predecessor E.successor u v hEdge
  rw [hSource] at hIn
  exact RoutedEndpoints.source_hasNoIncoming E.predecessor E.successor E.source E.sourcePred hIn

/-- The complete actual local routine admits an approximate zero only
at a decodable noninitial endpoint or in the explicit distinguished-source
cap. The latter is the single region replaced by the boundary entrance. -/
theorem field_approx_zero_endpoint_or_source {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : H / 2 + 3 * h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |field E.predecessor E.successor u v phase x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (EndpointCaps.body x)) ∨
      (u = E.source ∧ phase = .first ∧ parameter u v phase x < H) := by
  have hH : 0 < H := by linarith
  unfold field at hSmall
  split_ifs at hSmall with hStart hFinish
  · cases hPrevious : PhaseAdjacency.previous E.predecessor E.successor u v phase with
    | some route =>
        exact False.elim (EndpointCaps.not_small_of_lower _ ε hε hAccuracy
          (startRoutine_squareNorm_lower _ _ u v hEdge phase route hPrevious x H h hPositive hGap) hSmall)
    | none =>
        obtain ⟨hPhase, hNoIn⟩ := (PhaseAdjacency.previous_none_iff _ _ u v phase).mp hPrevious
        subst phase
        rw [startRoutine, hPrevious] at hSmall
        by_cases hSource : u = E.source
        · exact Or.inr ⟨hSource, rfl, hStart⟩
        · exact Or.inl (EndpointCaps.startField_endpoint E u v hEdge hNoIn hSource x H h ε
            hH hPositive hRadius hε hAccuracy hSmall)
  · cases hNext : PhaseAdjacency.next E.predecessor E.successor u v phase with
    | some route =>
        exact False.elim (EndpointCaps.not_small_of_lower _ ε hε hAccuracy
          (finishRoutine_squareNorm_lower _ _ u v hEdge phase route hNext x H h hPositive hGap) hSmall)
    | none =>
        obtain ⟨hPhase, hNoOut⟩ := (PhaseAdjacency.next_none_iff _ _ u v phase).mp hNext
        subst phase
        rw [finishRoutine, hNext] at hSmall
        exact Or.inl (EndpointCaps.finishField_endpoint E u v hEdge hNoOut (target_ne_source E u v hEdge)
          x H h ε hH hPositive hRadius hε hAccuracy hSmall)
  · exact False.elim (EndpointCaps.not_small_of_lower _ ε hε hAccuracy
      (PhaseCornerField.straightField_squareNorm_lower u v hEdge.2.2 phase x h hPositive) hSmall)

theorem field_approx_zero_solution_or_source {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hRadius : H / 2 + 3 * h < 1 / 4) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |field E.predecessor E.successor u v phase x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) ∨
      (u = E.source ∧ phase = .first ∧ parameter u v phase x < H) := by
  rcases field_approx_zero_endpoint_or_source E u v hEdge phase x H h ε hPositive hGap hRadius hε hAccuracy hSmall with hEndpoint | hSource
  · exact Or.inl hEndpoint.solution
  · exact Or.inr hSource

end RoutedPhaseField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
