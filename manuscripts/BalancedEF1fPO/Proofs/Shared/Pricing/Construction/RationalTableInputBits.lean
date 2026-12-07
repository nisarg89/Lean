import ArithmeticPrograms.Rational.RationalTableInputSize
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScalingNumeratorBits

/-!
# Entrywise bit size of rational valuation tables

For complexity statements, a canonical rational entry contributes the binary
lengths of its signed numerator magnitude and positive denominator. The total
entrywise size bounds the common denominator and every cleared numerator.
`RationalEntryArithmeticBits` supplies the separate bridge to the concrete
self-delimiting entry encoding and instance-length measure.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The common denominator's bit length is bounded by the entrywise input
size, with one bit for the empty table. -/
theorem natSize_rationalTableDen_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Nat.size (rationalTableDen v) ≤ 1 + rationalTableInputBits v := by
  have hsum :
      (∑ p : Fin n × Fin m, Nat.size (v p.1 p.2).den) ≤
        rationalTableInputBits v := by
    unfold rationalTableInputBits
    apply Finset.sum_le_sum
    intro p _
    omega
  exact (natSize_rationalTableDen_le v).trans (Nat.add_le_add_left hsum 1)

/-- Every cleared integer value has polynomial binary size in the rational
input length; the stated coarse linear bound is convenient downstream. -/
theorem natSize_rationalTableNum_le_inputBits {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    Nat.size (rationalTableNum v i g).natAbs ≤
      1 + 2 * rationalTableInputBits v := by
  have hsingle :
      Nat.size (v i g).num.natAbs + Nat.size (v i g).den ≤
        rationalTableInputBits v := by
    unfold rationalTableInputBits
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n × Fin m)))
      (f := fun p : Fin n × Fin m =>
        Nat.size (v p.1 p.2).num.natAbs +
          Nat.size (v p.1 p.2).den)
      (fun p _ => Nat.zero_le _)
      (Finset.mem_univ (i, g))
    simpa using h
  have hentry : Nat.size (v i g).num.natAbs ≤
      rationalTableInputBits v := by omega
  have hden := natSize_rationalTableDen_le_inputBits v
  have hnum := natSize_rationalTableNum_le v i g
  omega

end FairDivision.FE
