import Algorithms.Complexity.Kuhn.Triangulation.SpernerNIncidence

/-!
# Executable neighbor formula at a Kuhn cell's middle facet

For a facet obtained by dropping a non-extreme vertex, the neighboring cell
is an adjacent-transposition flip of the permutation, provided the moved
vertex remains in the nonnegative orthant. This is the constructive middle-
facet portion of the local adjacency operation needed by FE's End-of-Line
reduction. The extreme facets and the polynomial circuit implementation are
separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Return the adjacent Kuhn cell across a valid middle facet, or `none` if
the flip leaves the simplex or the dropped index is extreme. -/
def kuhnMiddleFacetNeighbor? {d q : ℕ}
    (c : Cell d q) (m : Fin (d + 1)) : Option (Cell d q) :=
  if hm0 : 0 < m.val then
    if hmn : m.val < d then
      if hv : ∀ i, 0 ≤ (c.base i : ℤ) +
          voff (flipPerm c.perm m hm0 hmn) m i then
        some (flipCell c m hm0 hmn hv)
      else none
    else none
  else none

/-- Any returned middle-facet neighbor is distinct and shares exactly the
requested facet. -/
theorem kuhnMiddleFacetNeighbor?_sound {d q : ℕ}
    (c c' : Cell d q) (m : Fin (d + 1))
    (h : kuhnMiddleFacetNeighbor? c m = some c') :
    c' ≠ c ∧ facetVerts c' m = facetVerts c m := by
  unfold kuhnMiddleFacetNeighbor? at h
  split_ifs at h with hm0 hmn hv
  · have heq : flipCell c m hm0 hmn hv = c' := Option.some.inj h
    subst c'
    exact ⟨flipCell_ne c m hm0 hmn hv,
      flipCell_facet c m hm0 hmn hv⟩
  all_goals cases h

/-- Every distinct cell sharing a middle facet is exactly the computable
adjacent-transposition neighbor, even if its facet index was not specified. -/
theorem kuhnMiddleFacetNeighbor?_complete {d q : ℕ}
    (c c' : Cell d q) (m m' : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d)
    (hfacet : facetVerts c m = facetVerts c' m') (hne : c' ≠ c) :
    kuhnMiddleFacetNeighbor? c m = some c' := by
  have hm' : m' = m := (facet_eq_index c c' m m' hm0 hmn hfacet).1
  subst m'
  rcases facet_eq_imp c c' m hm0 hmn hfacet with heq | ⟨hv, heq⟩
  · exact (hne heq).elim
  · subst c'
    simp [kuhnMiddleFacetNeighbor?, hm0, hmn, hv]

/-- Under the explicit nonnegative flip condition, the local operation
returns the CRNT adjacent-transposition cell. -/
theorem kuhnMiddleFacetNeighbor?_of_valid {d q : ℕ}
    (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d)
    (hv : ∀ i, 0 ≤ (c.base i : ℤ) +
      voff (flipPerm c.perm m hm0 hmn) m i) :
    kuhnMiddleFacetNeighbor? c m = some (flipCell c m hm0 hmn hv) := by
  simp [kuhnMiddleFacetNeighbor?, hm0, hmn, hv]

end FairDivision.FE
