import Complexitylib.Classes.P.Unary
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Canonical arithmetic for the bounded owner histogram

The histogram counts and Q are unary-polynomial quantities. Their canonical
rational count/Q therefore needs only the existing bounded maximum, remainder
and division FP combinators. This does NOT unary-expand arbitrary rational
source numerators or denominators. In particular it is not the chores q-2
entry worker, whose input integers may be exponentially large in bit length.

The gcd is the EXISTING Nat.gcd; the bounded common-divisor maximum is only
its certified unary implementation adapter. Rat.num_mkRat/den_mkRat provide
the exact existing canonical fraction representation, including division by
zero's total fallback. No new public word encoding is introduced here.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.HistogramArithmetic

open Complexity

abbrev Word := List Bool

/-- A direct bounded-search characterization of the existing natural gcd.
The nonzero denominator bounds every candidate; b=0 uses gcd(a,0)=a. -/
private theorem gcd_bounded (a b : ℕ) :
    (if b = 0 then a else
      (Finset.range (b + 1)).sup (fun j =>
        if a % j = 0 ∧ b % j = 0 then j else 0)) = Nat.gcd a b := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [if_neg hb]
    have hPositive := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      split_ifs with hd
      · exact Nat.le_of_dvd hPositive
          (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hd.1) (Nat.dvd_of_mod_eq_zero hd.2))
      · exact Nat.zero_le _
    · have hMember : Nat.gcd a b ∈ Finset.range (b + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.gcd_le_right a (Nat.pos_of_ne_zero hb)))
      have hMax := Finset.le_sup (f := fun j =>
        if a % j = 0 ∧ b % j = 0 then j else 0) hMember
      simpa only [Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b), and_self, ite_true] using hMax

/-- Canonical reduction of two unary-polynomial numbers is unary-polynomial,
using ONLY the existing bounded arithmetic compiler. -/
theorem gcd_unary {a b : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun z => Nat.gcd (a z) (b z)) := by
  have hTest : FPPred (fun z =>
      a (_root_.Complexity.pairFst z) % (_root_.Complexity.pairSnd z).length = 0 ∧
      b (_root_.Complexity.pairFst z) % (_root_.Complexity.pairSnd z).length = 0) :=
    (FPPred.eq (ha.lift.mod UnaryFn.index) (UnaryFn.const 0)).and
      (FPPred.eq (hb.lift.mod UnaryFn.index) (UnaryFn.const 0))
  have hCandidate := UnaryFn.ite hTest UnaryFn.index (UnaryFn.const 0)
  have hMaximum := (hb.add (UnaryFn.const 1)).bmax hCandidate
  apply (UnaryFn.ite (FPPred.eq hb (UnaryFn.const 0)) ha hMaximum).of_eq
  intro z
  simpa only [_root_.Complexity.pairFst_pair, _root_.Complexity.pairSnd_pair,
    List.length_replicate] using gcd_bounded (a z) (b z)

/-- Exact native numerator of the nonnegative histogram quotient. -/
theorem quotient_num (a b : ℕ) :
    ((a : ℚ) / (b : ℚ)).num =
      ((if b = 0 then 0 else a / Nat.gcd a b : ℕ) : ℤ) := by
  have hFraction : (a : ℚ) / (b : ℚ) = mkRat (a : ℤ) b := by
    simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (a : ℤ) b).symm
  rw [hFraction, Rat.num_mkRat]
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, if_false, Int.natAbs_natCast, Nat.gcd_comm,
      Int.natCast_ediv]

/-- Exact native denominator, with the existing rational zero fallback. -/
theorem quotient_den (a b : ℕ) :
    ((a : ℚ) / (b : ℚ)).den =
      (if b = 0 then 1 else b / Nat.gcd a b) := by
  have hFraction : (a : ℚ) / (b : ℚ) = mkRat (a : ℤ) b := by
    simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (a : ℤ) b).symm
  rw [hFraction, Rat.den_mkRat]
  simp only [Int.natAbs_natCast, Nat.gcd_comm]

/-- The actual canonical absolute numerator needed by the shared serializer. -/
theorem quotient_numAbs_unary {a b : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun z => ((a z : ℚ) / (b z : ℚ)).num.natAbs) := by
  have hGcd := gcd_unary ha hb
  apply (UnaryFn.ite (FPPred.eq hb (UnaryFn.const 0))
    (UnaryFn.const 0) (ha.div hGcd)).of_eq
  intro z
  rw [quotient_num, Int.natAbs_natCast]

/-- The actual canonical denominator needed by the shared serializer. -/
theorem quotient_den_unary {a b : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun z => ((a z : ℚ) / (b z : ℚ)).den) := by
  have hGcd := gcd_unary ha hb
  apply (UnaryFn.ite (FPPred.eq hb (UnaryFn.const 0))
    (UnaryFn.const 1) (hb.div hGcd)).of_eq
  intro z
  exact (quotient_den (a z) (b z)).symm

end FEBlueprint.CurrentExactHardness.HistogramArithmetic

#print axioms FEBlueprint.CurrentExactHardness.HistogramArithmetic.gcd_unary
#print axioms FEBlueprint.CurrentExactHardness.HistogramArithmetic.quotient_numAbs_unary
#print axioms FEBlueprint.CurrentExactHardness.HistogramArithmetic.quotient_den_unary
