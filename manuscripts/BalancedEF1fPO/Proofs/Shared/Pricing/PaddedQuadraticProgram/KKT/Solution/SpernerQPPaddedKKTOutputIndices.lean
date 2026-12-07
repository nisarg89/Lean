import FairDivision.Finite.ExactFairness.FinCastValue
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numeric positions of selected coordinates in the split LP output

The first split block is the positive copy of all QP variables followed by
row multipliers. The second block is the negative copy. These formulas let
a uniform RAM loop compute source indices from `n,m` and the selected
coordinate counter, without an input-dependent equivalence enumeration.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Finite

theorem spernerQPPaddedKKT_positive_var_index {n m : ℕ}
    (col : SpernerQPVar n m) :
    ((spernerQPPaddedKKTSplitFinEquiv n m)
      (.inl (.inl col))).val =
      ((spernerQPVarFinEquiv n m) col).val := by
  simp only [spernerQPPaddedKKTSplitFinEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.cast_apply,
    finSumFinEquiv_apply_left, Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd]

theorem spernerQPPaddedKKT_negative_var_index {n m : ℕ}
    (col : SpernerQPVar n m) :
    ((spernerQPPaddedKKTSplitFinEquiv n m)
      (.inr (.inl col))).val =
      n + (m + n) + spernerQPRowCount n m +
        ((spernerQPVarFinEquiv n m) col).val := by
  simp only [spernerQPPaddedKKTSplitFinEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.cast_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.cast_eq_cast', Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat] <;> omega

theorem spernerQPVar_xi_index {n m : ℕ} (i : Fin n) :
    ((spernerQPVarFinEquiv n m) (.xi i)).val = i.val := by
  simp [spernerQPVarFinEquiv, spernerQPVarSumEquiv,
    finSumFinEquiv_apply_left, Fin.val_castAdd, fin_val_typeCast]

theorem spernerQPVar_price_index {n m : ℕ} (g : Fin m) :
    ((spernerQPVarFinEquiv n m) (.price g)).val = n + g.val := by
  simp [spernerQPVarFinEquiv, spernerQPVarSumEquiv,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.val_castAdd, Fin.val_natAdd, Fin.val_addNat, fin_val_typeCast, Nat.add_comm]

end FairDivision.FE
