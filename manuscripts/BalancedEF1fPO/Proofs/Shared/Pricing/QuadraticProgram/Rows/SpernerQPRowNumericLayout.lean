import FairDivision.Finite.ExactFairness.FinCastValue
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteRows
import Mathlib.Tactic

/-!
# Literal numeric positions of the FE QP inequality rows

The first interval is the row-major `n × m` dual rectangle. The remaining
seven intervals are the manuscript's box and positive-part inequalities.
These formulas are the interface between finite row constructors and a
uniform RAM selector that has only natural-number indices.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Finite

private def rowCode (n m : ℕ) := spernerQPRowFinEquiv n m

theorem spernerQPRow_dual_index {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    ((rowCode n m) (.dual i g)).val = g.val + m * i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change g.val + m * i.val = _ <;>
    omega

theorem spernerQPRow_xiLower_index {n m : ℕ} (i : Fin n) :
    ((rowCode n m) (.xiLower i)).val = n * m + i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + i.val = _ <;>
    omega

theorem spernerQPRow_xiUpper_index {n m : ℕ} (i : Fin n) :
    ((rowCode n m) (.xiUpper i)).val = n * m + n + i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + i.val) = _ <;>
    omega

theorem spernerQPRow_priceLower_index {n m : ℕ} (g : Fin m) :
    ((rowCode n m) (.priceLower g)).val = n * m + 2 * n + g.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + (n + g.val)) = _ <;>
    omega

theorem spernerQPRow_priceUpper_index {n m : ℕ} (g : Fin m) :
    ((rowCode n m) (.priceUpper g)).val =
      n * m + 2 * n + m + g.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + (n + (m + g.val))) = _ <;>
    omega

theorem spernerQPRow_positiveLower_index {n m : ℕ} (i : Fin n) :
    ((rowCode n m) (.positiveLower i)).val =
      n * m + 2 * n + 2 * m + i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + (n + (m + (m + i.val)))) = _ <;>
    omega

theorem spernerQPRow_positiveUpper_index {n m : ℕ} (i : Fin n) :
    ((rowCode n m) (.positiveUpper i)).val =
      n * m + 3 * n + 2 * m + i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + (n + (m + (m + (n + i.val))))) = _ <;>
    omega

theorem spernerQPRow_positiveAboveXi_index {n m : ℕ} (i : Fin n) :
    ((rowCode n m) (.positiveAboveXi i)).val =
      n * m + 4 * n + 2 * m + i.val := by
  simp only [rowCode, spernerQPRowFinEquiv, Equiv.trans_apply,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast] <;>
    change n * m + (n + (n + (m + (m + (n + (n + i.val)))))) = _ <;>
    omega

end FairDivision.FE
