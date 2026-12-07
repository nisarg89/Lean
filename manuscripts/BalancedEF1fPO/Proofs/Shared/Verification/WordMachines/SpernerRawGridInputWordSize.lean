import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridQueryDecode
import ArithmeticPrograms.Rational.RationalEntryOutputBits
import Mathlib.Tactic

/-!
# Actual input length of a canonical FE grid-label query

The outer frame, rational instance, and padded Kuhn point all appear in
this measure. It supplies the input-size ruler for the uniform runtime
composition, including the bits used to delimit the instance.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Exact size of the Boolean word supplied to the label oracle. -/
theorem canonicalRawGridQuery_length
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    (kuhnLabelQueryInputWord
      (rationalInstanceBits v) (kuhnTopPointQueryList p)).length =
      2 * Nat.size (rationalInstanceBits v).length + 1 +
        (rationalInstanceBits v).length + kuhnCellWordBits d q := by
  simp [kuhnLabelQueryInputWord, lengthPrefixedNatBits_length,
    kuhnTopPointQueryList_length, List.length_append]
  omega

/-- The actual input word is linear in the rational-instance bit cost,
apart from the explicit fixed-width grid-point field. -/
theorem canonicalRawGridQuery_length_le_cost
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    (kuhnLabelQueryInputWord
      (rationalInstanceBits v) (kuhnTopPointQueryList p)).length ≤
      6 * rationalInstanceBitCost v + 7 + kuhnCellWordBits d q := by
  rw [canonicalRawGridQuery_length]
  have hlength := rationalInstanceBits_length_le_twice_cost v
  have hsize : Nat.size (rationalInstanceBits v).length ≤
      (rationalInstanceBits v).length :=
    Nat.size_le.2 (rationalInstanceBits v).length.lt_two_pow_self
  omega

/-- The arithmetic valuation size is paid for by the physical query. -/
theorem rationalTableInputBits_le_canonicalRawGridQuery_length
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    rationalTableInputBits v ≤
      (kuhnLabelQueryInputWord
        (rationalInstanceBits v) (kuhnTopPointQueryList p)).length := by
  have htable := rationalTableInputBits_le_instanceBits_length v
  rw [canonicalRawGridQuery_length]
  omega

/-- The concrete grid field is also paid for by the physical query. -/
theorem kuhnCellWordBits_le_canonicalRawGridQuery_length
    {d q m : ℕ} (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d q) :
    kuhnCellWordBits d q ≤
      (kuhnLabelQueryInputWord
        (rationalInstanceBits v) (kuhnTopPointQueryList p)).length := by
  rw [canonicalRawGridQuery_length]
  omega

end FairDivision.FE
