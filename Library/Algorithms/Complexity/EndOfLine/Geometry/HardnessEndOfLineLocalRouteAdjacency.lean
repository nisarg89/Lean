import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalBoundary
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalTurns
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineParameterEstimates
import Mathlib.Tactic

/-!
# Every pair of distinct successful local routes is an actual neighbor pair

A tube of a nonloop edge can meet its source-node box only through its
first phase, and its target-node box only through its last phase. Combined
with the already complete bend/junction classification, every two distinct
records returned by the local search are consecutive in the actual retained
phase graph, in one of the two orientations. This closes the combinatorial
part of local feature compatibility without a path-cover oracle.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace LocalRouteAdjacency

/-- Only the first phase of a nonloop edge can enter its source-node box. -/
theorem phase_at_source_vertex {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase) (r t : ℚ) (hr : r < 1 / 4)
    (hVertex : RationalJunctions.VertexTube x u r)
    (hTube : RationalTube.ClosedTube x u v phase r t) : phase = .first := by
  cases phase with
  | first => rfl
  | middle =>
      apply False.elim
      apply hne
      apply RationalJunctions.equal_of_common_close (x 2) u v r hr
      · exact hVertex 2
      · intro i
        exact hTube 2 i
  | last =>
      apply False.elim
      apply hne
      apply RationalJunctions.equal_of_common_close (x 2) u v r hr
      · exact hVertex 2
      · intro i
        exact hTube 2 i

/-- Only the last phase of a nonloop edge can enter its target-node box. -/
theorem phase_at_target_vertex {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase) (r t : ℚ) (hr : r < 1 / 4)
    (hVertex : RationalJunctions.VertexTube x v r)
    (hTube : RationalTube.ClosedTube x u v phase r t) : phase = .last := by
  cases phase with
  | first =>
      apply False.elim
      apply hne
      apply RationalJunctions.equal_of_common_close (x 0) u v r hr
      · intro i
        simpa [RationalTube.point] using hTube 0 i
      · exact hVertex 0
  | middle =>
      apply False.elim
      apply hne
      apply RationalJunctions.equal_of_common_close (x 0) u v r hr
      · intro i
        simpa [RationalTube.point] using hTube 0 i
      · exact hVertex 0
  | last => rfl

/-- An actual pair of incident graph edges gives the actual phase lookup
record at their common vertex, rather than an assumed adjacency relation. -/
theorem last_next_first {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (u v w : Fin N → Bool)
    (hOut : IsEdge P S v w) :
    PhaseAdjacency.next P S u v .last = some ((v, w), .first) := by
  have hHasOut := PhaseAdjacency.outgoing_of_edge P S v w hOut
  simp [PhaseAdjacency.next, hHasOut, hOut.1]

/-- Complete actual neighbor classification for the finite search.
No exponentially large global route list or supplied local path cover is
part of this statement. -/
theorem equal_or_neighbors {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (x : Fin 3 → Fin N → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase) (r : ℚ) (hr : r < 1 / 4)
    (hMember : ((u, v), phase) ∈ FiniteLocalRoutes.search P S x r)
    (hMember' : ((u', v'), phase') ∈ FiniteLocalRoutes.search P S x r) :
    ((u, v), phase) = ((u', v'), phase') ∨
      PhaseAdjacency.next P S u v phase = some ((u', v'), phase') ∨
      PhaseAdjacency.next P S u' v' phase' = some ((u, v), phase) := by
  obtain ⟨_, hEdge, t, _, _, hTube⟩ := (FiniteLocalRoutes.mem_search_iff P S x u v phase r).mp hMember
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ := (FiniteLocalRoutes.mem_search_iff P S x u' v' phase' r).mp hMember'
  rcases RationalTurns.search_pair_classification P S x u v u' v' phase phase' r hr hMember hMember' with
    hSame | hTurn | hVertex
  · rcases hSame with ⟨rfl, rfl, rfl⟩
    exact Or.inl rfl
  · rcases hTurn with ⟨rfl, rfl, second, hTurn, _⟩
    cases second <;> simp only [RationalTurns.AtTurn, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at hTurn
    · rcases hTurn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases hTurn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rcases hVertex with ⟨hShared, hBox⟩ | ⟨hShared, hBox⟩
    · subst v'
      have hFirst := phase_at_source_vertex x u v hEdge.2.2 phase r t hr hBox hTube
      have hLast := phase_at_target_vertex x u' u hEdge'.2.2 phase' r t' hr hBox hTube'
      subst phase
      subst phase'
      exact Or.inr (Or.inr (last_next_first P S u' u v hEdge))
    · subst u'
      have hLast := phase_at_target_vertex x u v hEdge.2.2 phase r t hr hBox hTube
      have hFirst := phase_at_source_vertex x v v' hEdge'.2.2 phase' r t' hr hBox hTube'
      subst phase
      subst phase'
      exact Or.inr (Or.inl (last_next_first P S u v v' hEdge'))

end LocalRouteAdjacency
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
