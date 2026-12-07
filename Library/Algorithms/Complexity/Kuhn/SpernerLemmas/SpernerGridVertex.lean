import Algorithms.Complexity.Kuhn.WordPrograms.SpernerMeshScale
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Succinct rational vertices of FE's Sperner simplex grid

A grid vertex stores integer barycentric coordinates summing to the mesh
scale. This is the vertex representation used by the manuscript's
computational-KKM lemma. The Kuhn cells, their local adjacency, and the
effective directed-door construction are separate modules.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A barycentric lattice point with `n` coordinates and denominator `q`.
Each coordinate is stored in the bounded type `Fin (q + 1)`. -/
structure SpernerGridVertex (n q : ℕ) where
  coord : Fin n → Fin (q + 1)
  sum_eq : ∑ i, (coord i).val = q

/-- Exact rational barycentric coordinates of a grid vertex. -/
def SpernerGridVertex.toWeight {n q : ℕ}
    (v : SpernerGridVertex n q) : Fin n → ℚ :=
  fun i => (v.coord i).val / (q : ℚ)

/-- The grid coordinates represent a point of the probability simplex. -/
theorem SpernerGridVertex.sum_toWeight {n q : ℕ}
    (v : SpernerGridVertex n q) (hq : 0 < q) :
    ∑ i, v.toWeight i = 1 := by
  have hqrat : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  calc
    ∑ i, v.toWeight i =
        (∑ i, ((v.coord i).val : ℚ)) / (q : ℚ) := by
          simp [SpernerGridVertex.toWeight, Finset.sum_div]
    _ = (q : ℚ) / (q : ℚ) := by
          congr 1
          exact_mod_cast v.sum_eq
    _ = 1 := div_self hqrat

/-- Every grid weight is nonnegative. -/
theorem SpernerGridVertex.toWeight_nonneg {n q : ℕ}
    (v : SpernerGridVertex n q) (hq : 0 < q) (i : Fin n) :
    0 ≤ v.toWeight i := by
  have hqrat : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  exact div_nonneg (by exact_mod_cast Nat.zero_le (v.coord i).val) hqrat

/-- The support of a grid weight is exactly its positive integer coordinates. -/
theorem SpernerGridVertex.toWeight_pos_iff {n q : ℕ}
    (v : SpernerGridVertex n q) (hq : 0 < q) (i : Fin n) :
    0 < v.toWeight i ↔ 0 < (v.coord i).val := by
  have hqrat : (0 : ℚ) < q := by exact_mod_cast hq
  simpa [SpernerGridVertex.toWeight] using
    (div_pos_iff_of_pos_right hqrat : 0 < ((v.coord i).val : ℚ) / (q : ℚ) ↔
      0 < ((v.coord i).val : ℚ))

/-- One coordinate fits within the binary width of the mesh denominator. -/
theorem SpernerGridVertex.coord_size_le {n q : ℕ}
    (v : SpernerGridVertex n q) (i : Fin n) :
    Nat.size (v.coord i).val ≤ Nat.size q := by
  apply Nat.size_le_size
  have h := (v.coord i).isLt
  omega

/-- A fixed-width encoding of all coordinates needs at most this many bits.
This is a size bound for the coordinate payload; it does not yet give a
verified serialization of cells or permutations. -/
def spernerGridVertexBitBound (n q : ℕ) : ℕ :=
  n * Nat.size q

end FairDivision.FE
