import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryLoopRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitInputCapRAM
import Mathlib.Tactic

/-!
# Cap arithmetic for public circuit dimensions

The source reduction accepts only headers with dimension at most twice
the Boolean input length. Consequently every canonical binary-scan
place is below the fixed input-derived cap, even though arbitrary
malformed headers may advertise far larger values. Source staged
without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitInputCapArithmetic

open CircuitCappedBinaryLoopRAM
open HZBinaryTrackUpdateRAM

/-- The power of two associated with `Nat.size` is at most twice one
plus the original number. -/
theorem two_pow_size_le_twice_succ
    (n : ℕ) :
    2 ^ Nat.size n ≤ 2 * (n + 1) := by
  cases hs : Nat.size n with
  | zero =>
      have hn : n = 0 :=
        Nat.size_eq_zero.mp hs
      simp [hn]
  | succ k =>
      have hk : k < Nat.size n := by
        omega
      have hpow : 2 ^ k ≤ n :=
        (Nat.lt_size).mp hk
      rw [pow_succ]
      nlinarith

/-- Every prefix of a canonical natural code fits under a cap that
exceeds its final binary place. -/
theorem encodedHeader_allPlacesBelowCap
    (cap n : ℕ)
    (hcap : 2 ^ Nat.size n < cap) :
    AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) := by
  intro pre suf hsplit
  have hlen : pre.length ≤ Nat.size n := by
    have hpre : pre.length ≤
        (Computability.encodeNat n).length := by
      rw [hsplit]
      simp
    simpa [encodeNat_length] using hpre
  have hplace :
      (pre.foldl binaryScanStep
        ⟨0, 1, false, false⟩).place =
        2 ^ pre.length := by
    simpa [binaryScanState] using
      (binaryScanState_invariant pre).2.1
  have hpower :
      2 ^ pre.length ≤
        2 ^ Nat.size n :=
    Nat.pow_le_pow_right (by decide) hlen
  rw [hplace]
  omega

/-- The physical cap prepared from input length is sufficient for a
source dimension accepted by the early size guard. -/
theorem encodedHeader_place_lt_inputCap
    (n L : ℕ)
    (hbound : n ≤ 2 * L) :
    2 ^ Nat.size n < 4 * (L + 1) := by
  have hpow := two_pow_size_le_twice_succ n
  nlinarith

/-- This packages the prefix condition for the capped binary reader
at the public source dimension. -/
theorem encodedHeader_capFit_of_dimension
    (n L : ℕ)
    (hbound : n ≤ 2 * L) :
    AllHeaderPlacesBelowCap
      (4 * (L + 1))
      ⟨0, 1, false, false⟩
      (Computability.encodeNat n) :=
  encodedHeader_allPlacesBelowCap
    (4 * (L + 1)) n
    (encodedHeader_place_lt_inputCap n L hbound)

/-- A quadratic physical word width provides the ordinary canonical
binary arithmetic bound for any guarded source dimension. -/
theorem encodedHeader_wordWidth_of_dimension
    (n L B : ℕ)
    (hbound : n ≤ 2 * L)
    (hB : 16 * (L + 1) ^ 2 < B) :
    2 ^ (Nat.size n + 1) < B := by
  have hpow := two_pow_size_le_twice_succ n
  rw [pow_succ]
  nlinarith

end CircuitInputCapArithmetic
end FairDivision.FE.Hardness
