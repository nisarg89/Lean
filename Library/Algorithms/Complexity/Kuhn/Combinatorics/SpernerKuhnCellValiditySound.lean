import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidityCorrect

/-!
# Accepted field tuples are preserved exactly

The finite parser checks all cell conditions, then constructs a cell without
altering any accepted binary field. This converse is needed to make invalid
End-of-Line words isolated and valid words canonical.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- If the finite validity parser accepts a field tuple, re-encoding the
returned cell gives exactly the original tuple. -/
theorem kuhnCellFields_of_accepted {d q : ℕ}
    (f : KuhnCellFields d q) (c : Cell d q)
    (h : kuhnCellFromFields? f = some c) :
    kuhnCellFields c = f := by
  by_cases hbound : ∀ i : Fin d, (f.perm i).toNat < d
  · by_cases hinj : Function.Injective (kuhnFieldPermFun f)
    · by_cases hsum : ∑ i : Fin (d + 1), (f.base i).toNat = q
      · by_cases hvalid : ∀ (k i : Fin (d + 1)),
            0 ≤ ((f.base i).toNat : ℤ) + voff (kuhnFieldPerm f hinj) k i
        · simp [kuhnCellFromFields?, hbound, hinj, hsum, hvalid] at h
          cases h
          have hbase :
              (kuhnCellFields {
                base := fun i => (f.base i).toNat
                perm := kuhnFieldPerm f hinj
                sum_base := hsum
                valid := hvalid
              }).base = f.base := by
            funext i
            apply BitVec.eq_of_toNat_eq
            simp [kuhnCellFields]
          have hperm :
              (kuhnCellFields {
                base := fun i => (f.base i).toNat
                perm := kuhnFieldPerm f hinj
                sum_base := hsum
                valid := hvalid
              }).perm = f.perm := by
            funext i
            apply BitVec.eq_of_toNat_eq
            change ((kuhnFieldPerm f hinj) i).val = (f.perm i).toNat
            change (kuhnFieldPermFun f i).val = (f.perm i).toNat
            simp [kuhnFieldPermFun, hbound i]
          cases f with
          | mk base perm =>
              exact congrArg₂ (KuhnCellFields.mk (d := d) (q := q)) hbase hperm
        · simp [kuhnCellFromFields?, hbound, hinj, hsum, hvalid] at h
      · simp [kuhnCellFromFields?, hbound, hinj, hsum] at h
    · simp [kuhnCellFromFields?, hbound, hinj] at h
  · simp [kuhnCellFromFields?, hbound] at h

end FairDivision.FE
