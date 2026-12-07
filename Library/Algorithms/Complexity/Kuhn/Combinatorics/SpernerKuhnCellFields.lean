import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacetNeighbor
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellBits
import Mathlib.Data.BitVec

/-!
# Fixed-width binary fields for a Kuhn top cell

The mathematical cell is determined by its bounded integer base and finite
permutation. Each coordinate fits in a fixed-width bit vector of width
`Nat.size q` or `Nat.size d`. The following map is injective; flattening
these fields into one Boolean-circuit word and decoding malformed words are
separate tasks.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The fixed-width coordinate and permutation fields of one Kuhn cell. -/
structure KuhnCellFields (d q : ℕ) where
  base : Fin (d + 1) → BitVec (Nat.size q)
  perm : Fin d → BitVec (Nat.size d)

/-- Every base and permutation entry fits in its exact declared width. -/
def kuhnCellFields {d q : ℕ} (c : Cell d q) : KuhnCellFields d q where
  base i := BitVec.ofNatLT (c.base i)
    (Nat.lt_of_le_of_lt (kuhnCell_base_le c i) (Nat.lt_size_self q))
  perm j := BitVec.ofNatLT (c.perm j).val
    (Nat.lt_of_lt_of_le (c.perm j).isLt
      (Nat.le_of_lt (Nat.lt_size_self d)))

/-- The field representation is injective on valid Kuhn cells. -/
theorem kuhnCellFields_injective {d q : ℕ} :
    Function.Injective (kuhnCellFields (d := d) (q := q)) := by
  intro c c' heq
  apply Cell.eq_of_base_perm
  · funext i
    have h := congrArg (fun x : KuhnCellFields d q => (x.base i).toNat) heq
    simpa [kuhnCellFields] using h
  · apply Equiv.ext
    intro j
    apply Fin.ext
    have h := congrArg (fun x : KuhnCellFields d q => (x.perm j).toNat) heq
    simpa [kuhnCellFields] using h

end FairDivision.FE
