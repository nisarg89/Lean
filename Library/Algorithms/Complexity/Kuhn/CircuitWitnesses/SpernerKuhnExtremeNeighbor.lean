import Algorithms.Complexity.Kuhn.Triangulation.SpernerNPredecessor
import Algorithms.Complexity.Kuhn.Triangulation.SpernerNLastFacet

/-!
# Executable extreme-facet Kuhn neighbors

The facet dropping vertex zero crosses by shifting the cell base and rotating
the permutation. The facet dropping the last vertex crosses by the inverse
predecessor operation. This module packages the pinned CRNT geometry as
partial finite operations for FE's future End-of-Line reduction.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Shift validity is a finite, decidable integer-coordinate check. -/
instance {d q : ℕ} (c : Cell (d + 1) q) : Decidable (ShiftValid c) := by
  unfold ShiftValid
  infer_instance

/-- The neighboring cell across the zero facet, when the reflected vertex
remains in the nonnegative simplex. -/
def kuhnZeroFacetNeighbor? {d q : ℕ}
    (c : Cell (d + 1) q) : Option (Cell (d + 1) q) :=
  if h : ShiftValid c then some (shiftCell c h) else none

/-- A returned zero-facet neighbor is distinct and shares the facet as its
last facet. -/
theorem kuhnZeroFacetNeighbor?_sound {d q : ℕ}
    (c c' : Cell (d + 1) q)
    (h : kuhnZeroFacetNeighbor? c = some c') :
    c' ≠ c ∧ facetVerts c' (Fin.last (d + 1)) = facetVerts c 0 := by
  unfold kuhnZeroFacetNeighbor? at h
  split_ifs at h with hv
  · have heq : shiftCell c hv = c' := Option.some.inj h
    subst c'
    exact ⟨shiftCell_ne c hv, shiftCell_facet c hv⟩

/-- Every distinct cell sharing the zero facet is exactly the computable
base-shift neighbor, regardless of the index at which the other cell presents
that facet. -/
theorem kuhnZeroFacetNeighbor?_complete {d q : ℕ}
    (c c' : Cell (d + 1) q) (m' : Fin (d + 2))
    (hfacet : facetVerts c 0 = facetVerts c' m') (hne : c' ≠ c) :
    kuhnZeroFacetNeighbor? c = some c' := by
  rcases facet0_eq_imp c c' m' hfacet with heq | ⟨hv, heq⟩
  · exact (hne heq).elim
  · subst c'
    simp [kuhnZeroFacetNeighbor?, hv]

/-- The neighboring cell across the last facet, when the coordinate to be
decremented is positive. -/
def kuhnLastFacetNeighbor? {d q : ℕ}
    (c : Cell (d + 1) q) : Option (Cell (d + 1) q) :=
  if h : DownValid c then some (predCell c h) else none

/-- A returned last-facet neighbor is distinct and shares the facet as its
zero facet. -/
theorem kuhnLastFacetNeighbor?_sound {d q : ℕ}
    (c c' : Cell (d + 1) q)
    (h : kuhnLastFacetNeighbor? c = some c') :
    c' ≠ c ∧ facetVerts c' 0 = facetVerts c (Fin.last (d + 1)) := by
  unfold kuhnLastFacetNeighbor? at h
  split_ifs at h with hv
  · have heq : predCell c hv = c' := Option.some.inj h
    subst c'
    constructor
    · intro heq'
      have hne := shiftCell_ne (predCell c hv) (shiftValid_predCell c hv)
      exact hne ((shiftCell_predCell c hv).trans heq'.symm)
    · have hs := shiftCell_facet (predCell c hv) (shiftValid_predCell c hv)
      rw [shiftCell_predCell c hv] at hs
      exact hs.symm

/-- Every distinct cell sharing the last facet is exactly the computable
predecessor, regardless of the index at which the other cell presents that
facet. -/
theorem kuhnLastFacetNeighbor?_complete {d q : ℕ}
    (c c' : Cell (d + 1) q) (m' : Fin (d + 2))
    (hfacet : facetVerts c (Fin.last (d + 1)) = facetVerts c' m')
    (hne : c' ≠ c) :
    kuhnLastFacetNeighbor? c = some c' := by
  rcases facetLast_eq_imp c c' m' hfacet with heq | ⟨_, hv, heq⟩
  · exact (hne heq).elim
  · have hd : DownValid c := heq ▸ downValid_shiftCell c' hv
    have hp : predCell c hd = c' := by
      subst c
      exact predCell_shiftCell c' hv
    simp [kuhnLastFacetNeighbor?, hd, hp]


end FairDivision.FE
