import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellPermDecode

/-!
# Total validity check for binary Kuhn-cell fields

Every field tuple is inspected by finite arithmetic tests. A tuple that fails
any cell condition yields `none`; successful tuples construct a genuine cell
whose proof fields certify the grid sum and every partial vertex inequality.
The parser is separate from the reader certificate until it compiles and its
round-trip and soundness properties have been audited.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Parse an arbitrary field tuple into a genuine Kuhn top cell when all
finite arithmetic constraints hold. -/
def kuhnCellFromFields? {d q : ℕ} (f : KuhnCellFields d q) :
    Option (Cell d q) :=
  if hbound : ∀ i : Fin d, (f.perm i).toNat < d then
    if hinj : Function.Injective (kuhnFieldPermFun f) then
      let p := kuhnFieldPerm f hinj
      if hsum : ∑ i : Fin (d + 1), (f.base i).toNat = q then
        if hvalid : ∀ (k i : Fin (d + 1)),
            0 ≤ ((f.base i).toNat : ℤ) + voff p k i then
          some {
            base := fun i => (f.base i).toNat
            perm := p
            sum_base := hsum
            valid := hvalid
          }
        else none
      else none
    else none
  else none

/-- Parse a flat Boolean word by first decoding its fixed-width fields and
then checking the exact cell constraints. -/
def kuhnCellFromWord? {d q : ℕ}
    (w : EOLWord (kuhnCellWordBits d q)) : Option (Cell d q) :=
  kuhnCellFromFields? (kuhnCellWordFields w)

end FairDivision.FE
