import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWord
import Mathlib.Data.Fintype.EquivFin

/-!
# Finiteness of mathematical Kuhn cells from their binary encoding

The compiled flat cell-word map is injective into a finite Boolean word
space. This proves finite state space for the mathematical recursive
Sperner graph without enumerating cells or claiming an efficient circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The Kuhn cells at any dimension and grid scale form a finite type. -/
theorem finite_kuhnCells (d q : ℕ) :
    Finite (CRNT.Analysis.SpernerN.Cell d q) := by
  exact Finite.of_injective
    (fun c : CRNT.Analysis.SpernerN.Cell d q =>
      kuhnCellFieldsWord (kuhnCellFields c))
    kuhnCellWord_injective

end FairDivision.FE
