import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout
import Mathlib.Tactic

/-!
# Inverse FE inequality-row numbering

The costed LP selector obtains a numeric row offset. Each equation below
identifies its finite constructor without an input-dependent enumeration.
The same equations will be used for matrix coefficients, RHS values, and
active-mask bits.


-/

set_option autoImplicit false

namespace FairDivision.FE

private def R (n m : ℕ) := spernerQPRowCount n m
private def e (n m : ℕ) := spernerQPRowFinEquiv n m

private theorem inverse_at {n m : ℕ}
    (row : SpernerQPRow n m) (k : Fin (R n m))
    (h : ((e n m) row).val = k.val) :
    (e n m).symm k = row := by
  have he : (e n m) row = k := Fin.ext h
  simpa [he] using (e n m).symm_apply_apply row

theorem spernerQPRow_decode_dual {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    (e n m).symm ⟨g.val + m * i.val, by
      rw [← spernerQPRow_dual_index]
      exact ((e n m) (.dual i g)).isLt⟩ = .dual i g := by
  apply inverse_at
  exact spernerQPRow_dual_index i g

theorem spernerQPRow_decode_xiLower {n m : ℕ}
    (i : Fin n) :
    (e n m).symm ⟨n * m + i.val, by
      rw [← spernerQPRow_xiLower_index]
      exact ((e n m) (.xiLower i)).isLt⟩ = .xiLower i := by
  apply inverse_at
  exact spernerQPRow_xiLower_index i

theorem spernerQPRow_decode_xiUpper {n m : ℕ}
    (i : Fin n) :
    (e n m).symm ⟨n * m + n + i.val, by
      rw [← spernerQPRow_xiUpper_index]
      exact ((e n m) (.xiUpper i)).isLt⟩ = .xiUpper i := by
  apply inverse_at
  exact spernerQPRow_xiUpper_index i

theorem spernerQPRow_decode_priceLower {n m : ℕ}
    (g : Fin m) :
    (e n m).symm ⟨n * m + 2 * n + g.val, by
      rw [← spernerQPRow_priceLower_index]
      exact ((e n m) (.priceLower g)).isLt⟩ = .priceLower g := by
  apply inverse_at
  exact spernerQPRow_priceLower_index g

theorem spernerQPRow_decode_priceUpper {n m : ℕ}
    (g : Fin m) :
    (e n m).symm ⟨n * m + 2 * n + m + g.val, by
      rw [← spernerQPRow_priceUpper_index]
      exact ((e n m) (.priceUpper g)).isLt⟩ = .priceUpper g := by
  apply inverse_at
  exact spernerQPRow_priceUpper_index g

theorem spernerQPRow_decode_positiveLower {n m : ℕ}
    (i : Fin n) :
    (e n m).symm ⟨n * m + 2 * n + 2 * m + i.val, by
      rw [← spernerQPRow_positiveLower_index]
      exact ((e n m) (.positiveLower i)).isLt⟩ = .positiveLower i := by
  apply inverse_at
  exact spernerQPRow_positiveLower_index i

theorem spernerQPRow_decode_positiveUpper {n m : ℕ}
    (i : Fin n) :
    (e n m).symm ⟨n * m + 3 * n + 2 * m + i.val, by
      rw [← spernerQPRow_positiveUpper_index]
      exact ((e n m) (.positiveUpper i)).isLt⟩ = .positiveUpper i := by
  apply inverse_at
  exact spernerQPRow_positiveUpper_index i

theorem spernerQPRow_decode_positiveAboveXi {n m : ℕ}
    (i : Fin n) :
    (e n m).symm ⟨n * m + 4 * n + 2 * m + i.val, by
      rw [← spernerQPRow_positiveAboveXi_index]
      exact ((e n m) (.positiveAboveXi i)).isLt⟩ = .positiveAboveXi i := by
  apply inverse_at
  exact spernerQPRow_positiveAboveXi_index i

end FairDivision.FE
