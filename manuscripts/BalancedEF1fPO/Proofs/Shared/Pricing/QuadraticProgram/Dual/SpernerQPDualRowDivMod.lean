import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout

/-!
# Row-major quotient and remainder for FE dual inequalities

The first `n*m` QP rows use Mathlib's row-major product rank. These two
identities justify the quotient and remainder arithmetic in the costed RAM
coefficient and RHS selector, including the case where the other dimension
is zero (no dual row then exists).


-/

set_option autoImplicit false

namespace FairDivision.FE

theorem spernerQP_dual_row_quotient {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    (g.val + m * i.val) / m = i.val := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) g.isLt
  simpa [Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt g.isLt]

theorem spernerQP_dual_row_remainder {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    (g.val + m * i.val) % m = g.val := by
  simpa [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt g.isLt]

end FairDivision.FE
