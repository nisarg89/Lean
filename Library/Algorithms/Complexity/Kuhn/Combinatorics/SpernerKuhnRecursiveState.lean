import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFinite
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFacePoint

/-!
# Dimension-tagged states for recursive Sperner routing

A mathematical state remembers a Kuhn cell in a nested face of positive
dimension. The extra `none` state is the external source at the color-zero
corner. Pointers and Boolean serialization are separate constructions.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A cell on one of the positive-dimensional nested simplex faces. -/
abbrev KuhnNestedCell (n q : ℕ) :=
  Σ j : Fin n, Cell (j.val + 1) q

/-- The finite recursive graph will use `none` for its external source. -/
abbrev KuhnRecursiveState (n q : ℕ) := Option (KuhnNestedCell n q)

/-- Every dimension-tagged mathematical cell has a finite encoding. -/
theorem finite_kuhnNestedCells (n q : ℕ) : Finite (KuhnNestedCell n q) := by
  letI : ∀ j : Fin n, Finite (Cell (j.val + 1) q) :=
    fun j => finite_kuhnCells (j.val + 1) q
  infer_instance

/-- The recursive state space, including its external source, is finite. -/
theorem finite_kuhnRecursiveState (n q : ℕ) : Finite (KuhnRecursiveState n q) := by
  letI : Finite (KuhnNestedCell n q) := finite_kuhnNestedCells n q
  infer_instance

/-- Proper colorings on all positive-dimensional nested faces, agreeing
pointwise under restriction from each face to the next smaller one. -/
structure KuhnNestedColoring (n q : ℕ) where
  color : (j : Fin n) → SpernerColoring (j.val + 1) q
  compatible : ∀ (j : Fin n) (hj : j.val + 1 < n)
      (p : Pt (j.val + 1) q),
      (kuhnFaceColor (color ⟨j.val + 1, hj⟩)).color p =
        (color j).color p

end FairDivision.FE
