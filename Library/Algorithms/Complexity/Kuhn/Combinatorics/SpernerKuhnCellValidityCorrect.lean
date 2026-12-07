import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidity

/-!
# Correctness of the total binary Kuhn-cell validity parser

The parser accepts every genuine cell. Its exact round trip makes malformed
word handling in the future End-of-Line circuits a separate, explicit issue.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- The finite validity parser accepts the fields of every genuine cell and
recovers that cell exactly. -/
theorem kuhnCellFromFields?_fields {d q : ℕ} (c : Cell d q) :
    kuhnCellFromFields? (kuhnCellFields c) = some c := by
  have hbound : ∀ i : Fin d,
      ((kuhnCellFields c).perm i).toNat < d := by
    intro i
    simpa [kuhnCellFields] using (c.perm i).isLt
  have hinj : Function.Injective
      (kuhnFieldPermFun (kuhnCellFields c)) := by
    rw [kuhnFieldPermFun_fields]
    exact c.perm.injective
  have hperm : kuhnFieldPerm (kuhnCellFields c) hinj = c.perm :=
    kuhnFieldPerm_fields c hinj
  have hsum : ∑ i : Fin (d + 1),
      ((kuhnCellFields c).base i).toNat = q := by
    simpa [kuhnCellFields] using c.sum_base
  have hvalid : ∀ (k i : Fin (d + 1)),
      0 ≤ ((((kuhnCellFields c).base i).toNat : ℤ) +
        voff (kuhnFieldPerm (kuhnCellFields c) hinj) k i) := by
    rw [hperm]
    simpa [kuhnCellFields] using c.valid
  unfold kuhnCellFromFields?
  simp only [dite_eq_left hbound, dite_eq_left hinj]
  simp only [dite_eq_left hsum, dite_eq_left hvalid]
  congr 1
  apply Cell.eq_of_base_perm
  · funext i
    simp [kuhnCellFields]
  · exact hperm

/-- Valid Kuhn cells survive flat word encoding and total decoding. -/
theorem kuhnCellFromWord?_cell {d q : ℕ} (c : Cell d q) :
    kuhnCellFromWord? (kuhnCellFieldsWord (kuhnCellFields c)) = some c := by
  simpa [kuhnCellFromWord?, kuhnCellWordFields_encode] using
    kuhnCellFromFields?_fields c

end FairDivision.FE
