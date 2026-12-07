import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryReaderRAM
import Lax109476Proofs.WordSolverSize
import Mathlib.Tactic

/-!
# One polynomial RAM word width for all raw FE query headers

The fixed reader guards its multiplication by the physical remaining tape
length.  This width accommodates every input word and the square of that
length, including malformed headers with very large numeric dimensions.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTQueryReaderBounds

open Lax759944.BinaryWordEncoding

/-- Linear in the binary input size. -/
def wordWidth (L : ℕ) : ℕ := 4 * (L + 4)

theorem raw_query_word_bounds (xs : List ℕ) :
    let L := bitSize xs
    let B := 2 ^ wordWidth L
    (xs.length + 4) ^ 2 < B ∧
    2 ^ L < B ∧
    (∀ z ∈ xs, z ≤ 2 ^ L) := by
  let L := bitSize xs
  let B := 2 ^ wordWidth L
  have hlen : xs.length ≤ L :=
    Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have hpow : L + 4 < 2 ^ (L + 4) := Nat.lt_two_pow_self
  have hsquare : (L + 4) ^ 2 < 2 ^ (2 * (L + 4)) := by
    have hh := Nat.pow_lt_pow_left hpow (by decide : 2 ≠ 0)
    simpa only [← pow_mul, Nat.mul_comm] using hh
  have hexp : 2 * (L + 4) ≤ wordWidth L := by
    unfold wordWidth
    omega
  have hlength : (xs.length + 4) ^ 2 < B :=
    ((Nat.pow_le_pow_left (by omega : xs.length + 4 ≤ L + 4) 2).trans_lt
      hsquare).trans_le
      (Nat.pow_le_pow_right (by decide) hexp)
  have hL : L < wordWidth L := by
    unfold wordWidth
    omega
  have hMB : 2 ^ L < B :=
    Nat.pow_lt_pow_right (by decide) hL
  have hwords : ∀ z ∈ xs, z ≤ 2 ^ L := by
    intro z hz
    exact ((Nat.lt_size_self z).trans_le
      (Nat.pow_le_pow_right (by decide)
        (Lax109476Proofs.WordSolverSize.member_size_le hz))).le
  exact ⟨hlength, hMB, hwords⟩

theorem raw_query_quadratic_margin (xs : List ℕ) :
    100 * (xs.length + 4) ^ 2 <
      2 ^ wordWidth (bitSize xs) := by
  let L := bitSize xs
  let A := L + 4
  have hlen : xs.length ≤ L :=
    Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have hpow : A < 2 ^ A := Nat.lt_two_pow_self
  have hsquare : A ^ 2 < 2 ^ (2 * A) := by
    have hh := Nat.pow_lt_pow_left hpow (by decide : 2 ≠ 0)
    simpa only [← pow_mul, Nat.mul_comm] using hh
  have h100 : 100 ≤ 2 ^ (2 * A) := by
    calc
      100 ≤ 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (2 * A) :=
        Nat.pow_le_pow_right (by decide) (by dsimp [A, L]; omega)
  have hscaled : 100 * A ^ 2 < 2 ^ (4 * A) := by
    calc
      100 * A ^ 2 ≤ 2 ^ (2 * A) * A ^ 2 :=
        Nat.mul_le_mul_right _ h100
      _ < 2 ^ (2 * A) * 2 ^ (2 * A) :=
        Nat.mul_lt_mul_of_pos_left hsquare (by positivity)
      _ = 2 ^ (4 * A) := by
        rw [← pow_add]
        congr 1
        omega
  calc
    100 * (xs.length + 4) ^ 2 ≤ 100 * A ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [A, L]; omega) 2)
    _ < 2 ^ (4 * A) := hscaled
    _ = 2 ^ wordWidth (bitSize xs) := by
      simp [wordWidth, A, L]

end FairDivision.FE.SpernerQPPaddedKKTQueryReaderBounds
