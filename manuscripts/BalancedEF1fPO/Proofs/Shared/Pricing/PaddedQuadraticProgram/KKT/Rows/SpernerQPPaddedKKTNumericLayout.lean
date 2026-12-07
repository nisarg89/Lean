import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTOutputIndices
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Literal numeric intervals of the fixed padded KKT LP

The six row families and four split-column families occupy consecutive
intervals.  These formulas are the pure layout contract for the eventual
uniform RAM datum selector.  They do not depend on the active-row mask.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def V (n m : ℕ) : ℕ := n + (m + n)
private def R (n m : ℕ) : ℕ := spernerQPRowCount n m

theorem padded_primal_row_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m) (.primal row)).val =
      ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv,
    finSumFinEquiv_apply_left, Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_addNat] <;> omega

theorem padded_multiplier_row_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m) (.multiplier row)).val =
      R n m + ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv, R,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_stationarityLower_row_index {n m : ℕ}
    (col : SpernerQPVar n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m)
      (.stationarityLower col)).val =
      2 * R n m + ((spernerQPVarFinEquiv n m) col).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv, R, V,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_stationarityUpper_row_index {n m : ℕ}
    (col : SpernerQPVar n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m)
      (.stationarityUpper col)).val =
      2 * R n m + V n m +
        ((spernerQPVarFinEquiv n m) col).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv, R, V,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_tightUpper_row_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m)
      (.tightUpper row)).val =
      2 * R n m + 2 * V n m +
        ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv, R, V,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_inactiveZero_row_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTRowFinEquiv n m)
      (.inactiveZero row)).val =
      3 * R n m + 2 * V n m +
        ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTRowFinEquiv,
    spernerQPPaddedKKTRowCodeEquiv, R, V,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_positive_multiplier_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTSplitFinEquiv n m)
      (.inl (.inr row))).val =
      V n m + ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTSplitFinEquiv, V,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem padded_negative_multiplier_index {n m : ℕ}
    (row : SpernerQPRow n m) :
    ((spernerQPPaddedKKTSplitFinEquiv n m)
      (.inr (.inr row))).val =
      2 * V n m + R n m +
        ((spernerQPRowFinEquiv n m) row).val := by
  simp [spernerQPPaddedKKTSplitFinEquiv, V, R,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

end FairDivision.FE
