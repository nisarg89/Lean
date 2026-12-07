import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTCardinality
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteUpperProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedConcreteDenBits
import Mathlib.Tactic

/-!
# A polynomial augmented-entry bound for the FE selected QP KKT system

The active set can contain no more rows than the fixed manuscript QP.
The generic KKT cardinal formulas and the existing computable `Fin`
enumerations then bound the augmented matrix entry count by a polynomial
in agents and items, uniformly over the unknown active pattern.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The active subset has at most the fixed number of FE QP rows. -/
theorem spernerQPActive_card_le_rowCount {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) :
    active.card ≤ spernerQPRowCount n m := by
  classical
  have hsubset := Finset.card_le_card (Finset.subset_univ active)
  have hcard := Fintype.card_congr (spernerQPRowFinEquiv n m)
  simpa only [Finset.card_univ, hcard, Fintype.card_fin] using hsubset

/-- The computable variable enumeration has the advertised column count. -/
theorem card_spernerQPVar (n m : ℕ) :
    Fintype.card (SpernerQPVar n m) = spernerQPVarCount n m := by
  classical
  simpa only [spernerQPVarCount, Fintype.card_fin] using
    (Fintype.card_congr (spernerQPVarFinEquiv n m))

/-- The computable row enumeration has the advertised inequality count. -/
theorem card_spernerQPRow (n m : ℕ) :
    Fintype.card (SpernerQPRow n m) = spernerQPRowCount n m := by
  classical
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (spernerQPRowFinEquiv n m))

/-- Exact entry-count formula before bounding the active cardinality. -/
theorem spernerQPKKTEntryCount_eq {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) :
    spernerQPKKTEntryCount active =
      (spernerQPRowCount n m + 2 * active.card +
        2 * spernerQPVarCount n m) *
      (1 + spernerQPVarCount n m + active.card) := by
  classical
  unfold spernerQPKKTEntryCount
  rw [Fintype.card_prod, card_finiteKKTRow,
    card_option_finiteKKTColumn,
    card_spernerQPRow, card_spernerQPVar]

/-- Concrete polynomial upper envelope for the augmented FE KKT entry
count. Its two factors bound the weak-row and augmented-column counts. -/
def spernerQPKKTEntryPolynomial (n m : ℕ) : ℕ :=
  (3 * (n * m) + 19 * n + 8 * m) *
    (1 + n * m + 7 * n + 3 * m)

/-- Entry count is polynomial in agents and items, uniformly over the
active pattern selected by the KKT certificate. -/
theorem spernerQPKKTEntryCount_le_polynomial {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) :
    spernerQPKKTEntryCount active ≤
      spernerQPKKTEntryPolynomial n m := by
  have ha := spernerQPActive_card_le_rowCount active
  rw [spernerQPKKTEntryCount_eq]
  have hrows :
      spernerQPRowCount n m + 2 * active.card +
          2 * spernerQPVarCount n m ≤
        3 * spernerQPRowCount n m +
          2 * spernerQPVarCount n m := by omega
  have hcols :
      1 + spernerQPVarCount n m + active.card ≤
        1 + spernerQPVarCount n m +
          spernerQPRowCount n m := by omega
  calc
    (spernerQPRowCount n m + 2 * active.card +
        2 * spernerQPVarCount n m) *
      (1 + spernerQPVarCount n m + active.card) ≤
        (3 * spernerQPRowCount n m +
          2 * spernerQPVarCount n m) *
        (1 + spernerQPVarCount n m +
          spernerQPRowCount n m) :=
      Nat.mul_le_mul hrows hcols
    _ = spernerQPKKTEntryPolynomial n m := by
      simp only [spernerQPRowCount, spernerQPVarCount,
        spernerQPKKTEntryPolynomial]
      ring

end FairDivision.FE
