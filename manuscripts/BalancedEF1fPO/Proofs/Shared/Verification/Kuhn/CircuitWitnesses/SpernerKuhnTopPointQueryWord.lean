import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerGridCRNTBridge
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecode
import Algorithms.Complexity.EndOfLine.Words.EndOfLineWordList

/-!
# A concrete Boolean word for rational top-grid label queries

The exact FE label oracle receives a rational grid vertex. We serialize its
integer barycentric coordinates using the already proved Kuhn-cell field
codec, with zero permutation fields. The latter are padding; they let this
small interface reuse the compiled field parser and its inverse. The word
length remains polynomial in the grid parameters. This representation result
does not claim a polynomial-time label algorithm.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A top-grid point encoded in the existing fixed-width Kuhn field word.
Only the barycentric `base` fields carry information. -/
def kuhnTopPointQueryWord {d q : ℕ} (p : Pt d q) :
    EOLWord (kuhnCellWordBits d q) :=
  kuhnCellFieldsWord {
    base := fun i => BitVec.ofNatLT (p.1 i)
      (Nat.lt_of_le_of_lt (crntPt_coord_le p i) (Nat.lt_size_self q))
    perm := fun _ => 0
  }

/-- Decode a padded query word only when its barycentric mass is exactly
the declared mesh scale. The permutation padding is ignored. -/
def kuhnTopPointFromQueryWord? {d q : ℕ}
    (w : EOLWord (kuhnCellWordBits d q)) : Option (Pt d q) :=
  let f := kuhnCellWordFields w
  if hsum : ∑ i : Fin (d + 1), (f.base i).toNat = q then
    some ⟨fun i => (f.base i).toNat, hsum⟩
  else
    none

/-- A genuine query point survives the padded word representation. -/
theorem kuhnTopPointFromQueryWord?_encode {d q : ℕ} (p : Pt d q) :
    kuhnTopPointFromQueryWord? (kuhnTopPointQueryWord p) = some p := by
  simp only [kuhnTopPointFromQueryWord?, kuhnTopPointQueryWord,
    kuhnCellWordFields_encode, BitVec.toNat_ofNatLT]
  simp only [p.2, dite_true]
  apply congrArg some
  apply Subtype.ext
  rfl

/-- Boolean-list form of the rational grid query input. -/
def kuhnTopPointQueryList {d q : ℕ} (p : Pt d q) : List Bool :=
  eolWordToList (kuhnTopPointQueryWord p)

@[simp] theorem kuhnTopPointQueryList_length {d q : ℕ} (p : Pt d q) :
    (kuhnTopPointQueryList p).length = kuhnCellWordBits d q := by
  exact eolWordToList_length _

end FairDivision.FE
