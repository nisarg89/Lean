import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellOrientation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Pair-comparison orientation of a Kuhn cell

The simple-root permutation sign is given by one order comparison for each
ordered pair of root positions. This is an explicit finite expression for
the orientation factor used by the nested door graph.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Root-permutation orientation as an ordered-pair comparison product. -/
def kuhnCellSignComparison {d q : ℕ} (c : Cell d q) : ℤ :=
  ((∏ j : Fin d, ∏ i ∈ Finset.Iio j,
      if c.perm i < c.perm j then (1 : ℤˣ) else -1) : ℤ)

/-- Mathlib's inversion formula agrees exactly with the cell orientation. -/
theorem kuhnCellSign_eq_comparison {d q : ℕ} (c : Cell d q) :
    (kuhnCellSign c : ℤ) = kuhnCellSignComparison c := by
  rw [kuhnCellSign, Equiv.Perm.sign_eq_prod_prod_Iio]
  unfold kuhnCellSignComparison
  simp only [Units.coe_prod, apply_ite, Units.val_one, Units.coe_neg_one]

end FairDivision.FE
