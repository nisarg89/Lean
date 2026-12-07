import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourceCollar
import Mathlib.Tactic

/-!
# Localization of same-edge phase overlaps to the two actual bends

A routed edge has only two consecutive bends. Two distinct phases cannot
both pass close to one query unless they are consecutive and the query lies
in the same-radius box of their shared bend. First and last phases cannot
conflict. Together with graph-junction localization, this identifies every
possible ambiguity in the implemented local route search.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalTurns

/-- The first bend is (u,u,v), and the second is (u,v,v). -/
def corner {N : ℕ} (u v : Fin N → Bool) (second : Bool) : Fin 3 → Fin N → ℚ :=
  Fin.cases (fun i => RationalTube.bit (u i))
    (Fin.cases (fun i => RationalTube.bit (if second then v i else u i))
      (fun _ i => RationalTube.bit (v i)))

def CornerTube {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (second : Bool) (r : ℚ) : Prop :=
  ∀ block i, |x block i - corner u v second block i| ≤ r

/-- Unordered consecutive phase pairs at a specified bend. -/
def AtTurn (phase phase' : Phase) (second : Bool) : Prop :=
  if second then
    (phase = .middle ∧ phase' = .last) ∨ (phase = .last ∧ phase' = .middle)
  else
    (phase = .first ∧ phase' = .middle) ∨ (phase = .middle ∧ phase' = .first)

/-- A first and last segment of one nonloop edge cannot have overlapping
narrow tubes, since their middle blocks are distinct binary labels. -/
theorem first_last_disjoint {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (hne : u ≠ v) (r t t' : ℚ) (hr : r < 1 / 4)
    (hFirst : RationalTube.ClosedTube x u v .first r t)
    (hLast : RationalTube.ClosedTube x u v .last r t') : False := by
  apply hne
  apply RationalJunctions.equal_of_common_close (x 1) u v r hr
  · intro i
    have h := hFirst 1 i
    change |x 1 i - RationalTube.bit (u i)| ≤ r at h
    change |x 1 i - RationalTube.bit (u i)| ≤ r
    exact h
  · intro i
    have h := hLast 1 i
    change |x 1 i - RationalTube.bit (v i)| ≤ r at h
    change |x 1 i - RationalTube.bit (v i)| ≤ r
    exact h

/-- Intersecting first/middle tubes name the actual first bend box. -/
theorem first_middle_corner {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (r t t' : ℚ)
    (hFirst : RationalTube.ClosedTube x u v .first r t)
    (hMiddle : RationalTube.ClosedTube x u v .middle r t') :
    CornerTube x u v false r := by
  intro block i
  fin_cases block
  · simpa [corner, RationalTube.point] using hFirst 0 i
  · have h := hFirst 1 i
    change |x 1 i - RationalTube.bit (u i)| ≤ r at h
    change |x 1 i - RationalTube.bit (u i)| ≤ r
    exact h
  · have h := hMiddle 2 i
    change |x 2 i - RationalTube.bit (v i)| ≤ r at h
    change |x 2 i - RationalTube.bit (v i)| ≤ r
    exact h

/-- Intersecting middle/last tubes name the actual second bend box. -/
theorem middle_last_corner {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (r t t' : ℚ)
    (hMiddle : RationalTube.ClosedTube x u v .middle r t)
    (hLast : RationalTube.ClosedTube x u v .last r t') :
    CornerTube x u v true r := by
  intro block i
  fin_cases block
  · simpa [corner, RationalTube.point] using hMiddle 0 i
  · have h := hLast 1 i
    change |x 1 i - RationalTube.bit (v i)| ≤ r at h
    change |x 1 i - RationalTube.bit (v i)| ≤ r
    exact h
  · have h := hLast 2 i
    change |x 2 i - RationalTube.bit (v i)| ≤ r at h
    change |x 2 i - RationalTube.bit (v i)| ≤ r
    exact h

/-- Every same-edge conflict between distinct phases occurs at its unique
consecutive bend, including the reversed order of the search entries. -/
theorem distinct_phases_at_turn {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (hne : u ≠ v) (phase phase' : Phase)
    (hDifferent : phase ≠ phase') (r t t' : ℚ) (hr : r < 1 / 4)
    (hTube : RationalTube.ClosedTube x u v phase r t)
    (hTube' : RationalTube.ClosedTube x u v phase' r t') :
    ∃ second : Bool, AtTurn phase phase' second ∧ CornerTube x u v second r := by
  cases phase <;> cases phase'
  · exact False.elim (hDifferent rfl)
  · exact ⟨false, Or.inl ⟨rfl, rfl⟩,
      first_middle_corner x u v r t t' hTube hTube'⟩
  · exact False.elim (first_last_disjoint x u v hne r t t' hr hTube hTube')
  · exact ⟨false, Or.inr ⟨rfl, rfl⟩,
      first_middle_corner x u v r t' t hTube' hTube⟩
  · exact False.elim (hDifferent rfl)
  · exact ⟨true, Or.inl ⟨rfl, rfl⟩,
      middle_last_corner x u v r t t' hTube hTube'⟩
  · exact False.elim (first_last_disjoint x u v hne r t' t hr hTube' hTube)
  · exact ⟨true, Or.inr ⟨rfl, rfl⟩,
      middle_last_corner x u v r t' t hTube' hTube⟩
  · exact False.elim (hDifferent rfl)

/-- Complete classification of two successful local route records. They
are identical, form one actual same-edge bend, or meet at an actual shared
graph vertex. No other local case has to be delegated to a path oracle. -/
theorem search_pair_classification {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin 3 → Fin N → ℚ) (u v u' v' : Fin N → Bool)
    (phase phase' : Phase) (r : ℚ) (hr : r < 1 / 4)
    (h : ((u, v), phase) ∈ FiniteLocalRoutes.search P S x r)
    (h' : ((u', v'), phase') ∈ FiniteLocalRoutes.search P S x r) :
    (u = u' ∧ v = v' ∧ phase = phase') ∨
      (u = u' ∧ v = v' ∧ ∃ second,
        AtTurn phase phase' second ∧ CornerTube x u v second r) ∨
      ((u = v' ∧ RationalJunctions.VertexTube x u r) ∨
        (v = u' ∧ RationalJunctions.VertexTube x v r)) := by
  by_cases hSame : u = u' ∧ v = v'
  · rcases hSame with ⟨rfl, rfl⟩
    by_cases hPhase : phase = phase'
    · exact Or.inl ⟨rfl, rfl, hPhase⟩
    · obtain ⟨_, hEdge, t, _, _, hTube⟩ :=
        (FiniteLocalRoutes.mem_search_iff P S x u v phase r).mp h
      obtain ⟨_, _, t', _, _, hTube'⟩ :=
        (FiniteLocalRoutes.mem_search_iff P S x u v phase' r).mp h'
      exact Or.inr (Or.inl ⟨rfl, rfl,
        distinct_phases_at_turn x u v hEdge.2.2 phase phase' hPhase r t t' hr hTube hTube'⟩)
  · exact Or.inr (Or.inr (RationalJunctions.search_overlap_at_shared_vertex
      P S x u v u' v' phase phase' r hr hSame h h'))

/-- The two bend boxes of a nonloop edge are disjoint at the chosen
radius, since their middle blocks differ. -/
theorem corner_unique {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (hne : u ≠ v) (r : ℚ) (hr : r < 1 / 4)
    (hFirst : CornerTube x u v false r) (hSecond : CornerTube x u v true r) : False := by
  apply hne
  apply RationalJunctions.equal_of_common_close (x 1) u v r hr
  · intro i
    have h := hFirst 1 i
    change |x 1 i - RationalTube.bit (u i)| ≤ r at h
    change |x 1 i - RationalTube.bit (u i)| ≤ r
    exact h
  · intro i
    have h := hSecond 1 i
    change |x 1 i - RationalTube.bit (v i)| ≤ r at h
    change |x 1 i - RationalTube.bit (v i)| ≤ r
    exact h

end RationalTurns
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
