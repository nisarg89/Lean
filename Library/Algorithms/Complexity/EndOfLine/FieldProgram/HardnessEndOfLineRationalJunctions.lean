import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFiniteLocalRoutes
import Mathlib.Tactic

/-!
# Localizing overlaps to actual End-of-Line graph junctions

When distinct graph edges both pass close to one rational query, the query
is within the same radius of their shared binary vertex. This is stronger
than merely saying that the edges are incident: it excludes a conflict
between unrelated phases away from a graph junction, including two-cycles.
The proof inspects the nine pairs of three-block segment phases and uses
only the constant binary blocks and unique predecessor/successor pointers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalJunctions

/-- A vertex box in the interior quarter/three-quarter embedding. -/
def VertexTube {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u : Fin N → Bool) (r : ℚ) : Prop :=
  ∀ block i, |x block i - RationalTube.bit (u i)| ≤ r

/-- Two binary blocks cannot lie within radius r<1/4 of the same block
unless they are equal. The strict margin also handles equality in either
closed tube membership test. -/
theorem equal_of_common_close {N : ℕ} (x : Fin N → ℚ)
    (u v : Fin N → Bool) (r : ℚ) (hr : r < 1 / 4)
    (hU : ∀ i, |x i - RationalTube.bit (u i)| ≤ r)
    (hV : ∀ i, |x i - RationalTube.bit (v i)| ≤ r) : u = v := by
  have hu := FiniteLocalRoutes.roundedBlock_of_close x u r hr hU
  have hv := FiniteLocalRoutes.roundedBlock_of_close x v r hr hV
  exact hu.symm.trans hv

/-- Distinct graph edges can have intersecting narrow closed tubes only
at one of their actual shared graph vertices. Two opposite edges of a
two-cycle are covered at either endpoint, without an extra promise. -/
theorem overlap_at_shared_vertex {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v u' v' : Fin N → Bool)
    (hEdge : IsEdge P S u v) (hEdge' : IsEdge P S u' v')
    (hDifferent : ¬ (u = u' ∧ v = v'))
    (phase phase' : Phase) (r t t' : ℚ) (hr : r < 1 / 4)
    (hTube : RationalTube.ClosedTube x u v phase r t)
    (hTube' : RationalTube.ClosedTube x u' v' phase' r t') :
    (u = v' ∧ VertexTube x u r) ∨ (v = u' ∧ VertexTube x v r) := by
  have hSourceImpossible (h : u = u') : False := by
    apply hDifferent
    refine ⟨h, ?_⟩
    rw [← hEdge.1, ← hEdge'.1, h]
  have hTargetImpossible (h : v = v') : False := by
    apply hDifferent
    refine ⟨?_, h⟩
    rw [← hEdge.2.1, ← hEdge'.2.1, h]
  cases phase <;> cases phase'
  · exfalso
    apply hSourceImpossible
    apply equal_of_common_close (x 0) u u' r hr
    · intro i
      have h := hTube 0 i
      change |x 0 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 0 i
      change |x 0 i - RationalTube.bit (u' i)| ≤ r at h
      exact h
  · exfalso
    apply hSourceImpossible
    apply equal_of_common_close (x 0) u u' r hr
    · intro i
      have h := hTube 0 i
      change |x 0 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 0 i
      change |x 0 i - RationalTube.bit (u' i)| ≤ r at h
      exact h
  · have hVertex : u = v' := by
      apply equal_of_common_close (x 1) u v' r hr
      · intro i
        have h := hTube 1 i
        change |x 1 i - RationalTube.bit (u i)| ≤ r at h
        exact h
      · intro i
        have h := hTube' 1 i
        change |x 1 i - RationalTube.bit (v' i)| ≤ r at h
        exact h
    refine Or.inl ⟨hVertex, ?_⟩
    intro block i
    fin_cases block
    · have h := hTube 0 i
      change |x 0 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · have h := hTube 1 i
      change |x 1 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · have h := hTube' 2 i
      change |x 2 i - RationalTube.bit (v' i)| ≤ r at h
      change |x 2 i - RationalTube.bit (u i)| ≤ r
      rw [hVertex]
      exact h
  · exfalso
    apply hSourceImpossible
    apply equal_of_common_close (x 0) u u' r hr
    · intro i
      have h := hTube 0 i
      change |x 0 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 0 i
      change |x 0 i - RationalTube.bit (u' i)| ≤ r at h
      exact h
  · exfalso
    apply hSourceImpossible
    apply equal_of_common_close (x 0) u u' r hr
    · intro i
      have h := hTube 0 i
      change |x 0 i - RationalTube.bit (u i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 0 i
      change |x 0 i - RationalTube.bit (u' i)| ≤ r at h
      exact h
  · exfalso
    apply hTargetImpossible
    apply equal_of_common_close (x 2) v v' r hr
    · intro i
      have h := hTube 2 i
      change |x 2 i - RationalTube.bit (v i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 2 i
      change |x 2 i - RationalTube.bit (v' i)| ≤ r at h
      exact h
  · have hVertex : v = u' := by
      apply equal_of_common_close (x 1) v u' r hr
      · intro i
        have h := hTube 1 i
        change |x 1 i - RationalTube.bit (v i)| ≤ r at h
        exact h
      · intro i
        have h := hTube' 1 i
        change |x 1 i - RationalTube.bit (u' i)| ≤ r at h
        exact h
    refine Or.inr ⟨hVertex, ?_⟩
    intro block i
    fin_cases block
    · have h := hTube' 0 i
      change |x 0 i - RationalTube.bit (u' i)| ≤ r at h
      change |x 0 i - RationalTube.bit (v i)| ≤ r
      rw [hVertex]
      exact h
    · have h := hTube 1 i
      change |x 1 i - RationalTube.bit (v i)| ≤ r at h
      exact h
    · have h := hTube 2 i
      change |x 2 i - RationalTube.bit (v i)| ≤ r at h
      exact h
  · exfalso
    apply hTargetImpossible
    apply equal_of_common_close (x 2) v v' r hr
    · intro i
      have h := hTube 2 i
      change |x 2 i - RationalTube.bit (v i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 2 i
      change |x 2 i - RationalTube.bit (v' i)| ≤ r at h
      exact h
  · exfalso
    apply hTargetImpossible
    apply equal_of_common_close (x 1) v v' r hr
    · intro i
      have h := hTube 1 i
      change |x 1 i - RationalTube.bit (v i)| ≤ r at h
      exact h
    · intro i
      have h := hTube' 1 i
      change |x 1 i - RationalTube.bit (v' i)| ≤ r at h
      exact h

/-- Applied directly to the executable six-route search, all conflicts
between different edges are localized to a shared node box. -/
theorem search_overlap_at_shared_vertex {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v u' v' : Fin N → Bool)
    (phase phase' : Phase) (r : ℚ) (hr : r < 1 / 4)
    (hDifferent : ¬ (u = u' ∧ v = v'))
    (h : ((u, v), phase) ∈ FiniteLocalRoutes.search P S x r)
    (h' : ((u', v'), phase') ∈ FiniteLocalRoutes.search P S x r) :
    (u = v' ∧ VertexTube x u r) ∨ (v = u' ∧ VertexTube x v r) := by
  obtain ⟨_, hEdge, t, _, _, hTube⟩ :=
    (FiniteLocalRoutes.mem_search_iff P S x u v phase r).mp h
  obtain ⟨_, hEdge', t', _, _, hTube'⟩ :=
    (FiniteLocalRoutes.mem_search_iff P S x u' v' phase' r).mp h'
  exact overlap_at_shared_vertex P S x u v u' v' hEdge hEdge' hDifferent
    phase phase' r t t' hr hTube hTube'

/-- A vertex recovered from any block of its narrow box is unambiguous. -/
theorem rounded_vertex {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u : Fin N → Bool) (r : ℚ) (hr : r < 1 / 4) (h : VertexTube x u r)
    (block : Fin 3) : FiniteLocalRoutes.roundedBlock (x block) = u :=
  FiniteLocalRoutes.roundedBlock_of_close (x block) u r hr (h block)

/-- Distinct vertex boxes of the chosen radius are disjoint. -/
theorem vertex_unique {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (r : ℚ) (hr : r < 1 / 4)
    (hU : VertexTube x u r) (hV : VertexTube x v r) : u = v :=
  equal_of_common_close (x 0) u v r hr (hU 0) (hV 0)

end RationalJunctions
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
