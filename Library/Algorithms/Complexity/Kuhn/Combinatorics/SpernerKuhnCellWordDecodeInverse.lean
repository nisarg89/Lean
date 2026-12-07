import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecode

/-!
# Exact flat-word reconstruction from its fixed-width fields

The parser of fixed-width fields loses no bits, including on malformed words.
This is the other half of the explicit word/field equivalence.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- `bitVecOfFn` preserves each bit under in-range indexing. -/
theorem bitVecOfFn_getLsb {w : ℕ} (f : Fin w → Bool) (i : Fin w) :
    (bitVecOfFn f).getLsb i = f i := by
  simpa only [BitVec.getLsb, BitVec.getLsbD] using
    bitVecOfFn_getLsbD f i

/-- Every fixed-length Boolean word is reconstructed exactly after parsing
its base and permutation fields. -/
theorem kuhnCellFieldsWord_decode {d q : ℕ}
    (w : EOLWord (kuhnCellWordBits d q)) :
    kuhnCellFieldsWord (kuhnCellWordFields w) = w := by
  unfold kuhnCellFieldsWord
  funext ix
  refine Fin.addCases (fun il => ?_) (fun ir => ?_) ix
  · rw [Fin.append_left]
    let ij := finProdFinEquiv.symm il
    change (bitVecOfFn (fun j : Fin (Nat.size q) =>
      w (Fin.castAdd (d * Nat.size d) (finProdFinEquiv (ij.1, j))))).getLsb ij.2 =
      w (Fin.castAdd (d * Nat.size d) il)
    rw [bitVecOfFn_getLsb]
    change w (Fin.castAdd (d * Nat.size d) (finProdFinEquiv ij)) = _
    rw [Equiv.apply_symm_apply]
  · rw [Fin.append_right]
    let ij := finProdFinEquiv.symm ir
    change (bitVecOfFn (fun j : Fin (Nat.size d) =>
      w (Fin.natAdd ((d + 1) * Nat.size q) (finProdFinEquiv (ij.1, j))))).getLsb ij.2 =
      w (Fin.natAdd ((d + 1) * Nat.size q) ir)
    rw [bitVecOfFn_getLsb]
    change w (Fin.natAdd ((d + 1) * Nat.size q) (finProdFinEquiv ij)) = _
    rw [Equiv.apply_symm_apply]

end FairDivision.FE
