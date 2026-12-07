import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWord

/-!
# Total decoding of flat Kuhn-cell field words

A word is always parsed into fixed-width fields, even when those fields do
not describe a valid Kuhn cell. Validity checking against the grid bound and
permutation constraints remains a separate step.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Form a width-`w` bit vector from its little-endian Boolean bits. -/
def bitVecOfFn {w : ℕ} (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

/-- Every in-range bit of `bitVecOfFn` is the corresponding input bit. -/
theorem bitVecOfFn_getLsbD {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    (bitVecOfFn f).getLsbD i.val = f i := by
  simp only [bitVecOfFn, BitVec.getLsbD_cast,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

/-- Parse the base and permutation fields of any fixed-length word. -/
def kuhnCellWordFields {d q : ℕ}
    (w : EOLWord (kuhnCellWordBits d q)) : KuhnCellFields d q where
  base i := bitVecOfFn (fun j : Fin (Nat.size q) =>
    w (Fin.castAdd (d * Nat.size d) (finProdFinEquiv (i, j))))
  perm i := bitVecOfFn (fun j : Fin (Nat.size d) =>
    w (Fin.natAdd ((d + 1) * Nat.size q) (finProdFinEquiv (i, j))))

/-- Every valid field tuple is recovered by parsing its flat word. -/
theorem kuhnCellWordFields_encode {d q : ℕ} (f : KuhnCellFields d q) :
    kuhnCellWordFields (kuhnCellFieldsWord f) = f := by
  have hbase : (kuhnCellWordFields (kuhnCellFieldsWord f)).base = f.base := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let bit : Fin (Nat.size q) := ⟨j, hj⟩
    change (bitVecOfFn (fun k : Fin (Nat.size q) =>
      kuhnCellFieldsWord f
        (Fin.castAdd (d * Nat.size d) (finProdFinEquiv (i, k))))).getLsbD bit.val =
      (f.base i).getLsbD bit.val
    simpa only [kuhnCellFieldsWord, Fin.append_left,
      Equiv.symm_apply_apply, Prod.fst, Prod.snd,
      BitVec.getLsbD, BitVec.getLsb] using
      (bitVecOfFn_getLsbD
        (fun k : Fin (Nat.size q) =>
          kuhnCellFieldsWord f
            (Fin.castAdd (d * Nat.size d) (finProdFinEquiv (i, k)))) bit)
  have hperm : (kuhnCellWordFields (kuhnCellFieldsWord f)).perm = f.perm := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let bit : Fin (Nat.size d) := ⟨j, hj⟩
    change (bitVecOfFn (fun k : Fin (Nat.size d) =>
      kuhnCellFieldsWord f
        (Fin.natAdd ((d + 1) * Nat.size q) (finProdFinEquiv (i, k))))).getLsbD bit.val =
      (f.perm i).getLsbD bit.val
    simpa only [kuhnCellFieldsWord, Fin.append_right,
      Equiv.symm_apply_apply, Prod.fst, Prod.snd,
      BitVec.getLsbD, BitVec.getLsb] using
      (bitVecOfFn_getLsbD
        (fun k : Fin (Nat.size d) =>
          kuhnCellFieldsWord f
            (Fin.natAdd ((d + 1) * Nat.size q) (finProdFinEquiv (i, k)))) bit)
  cases f with
  | mk base perm =>
      exact congrArg₂ (KuhnCellFields.mk (d := d) (q := q)) hbase hperm

end FairDivision.FE
