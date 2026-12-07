import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerGridVertex

/-!
# Aggregate binary payload bound for a Sperner grid vertex

The count below sums the binary widths of all bounded integer barycentric
coordinates. A fully verified fixed-width serialization and its decoder remain
separate from this arithmetic bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The coordinate payload of one grid point has the advertised polynomial
binary length. -/
theorem SpernerGridVertex.total_coord_size_le {n q : ℕ}
    (v : SpernerGridVertex n q) :
    (∑ i : Fin n, Nat.size (v.coord i).val) ≤
      spernerGridVertexBitBound n q := by
  calc
    (∑ i : Fin n, Nat.size (v.coord i).val) ≤
        ∑ _i : Fin n, Nat.size q := by
          apply Finset.sum_le_sum
          intro i _
          exact v.coord_size_le i
    _ = spernerGridVertexBitBound n q := by
          simp [spernerGridVertexBitBound]

end FairDivision.FE
