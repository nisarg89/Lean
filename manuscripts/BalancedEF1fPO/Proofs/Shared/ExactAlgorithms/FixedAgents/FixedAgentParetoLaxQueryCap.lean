import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxInputBits
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Explicit polynomial bit cap for each FE Pareto LP query

The matrix has `(2m + 3n + 2 + nm)` rows and `(nm + 1)` columns.
The height of a candidate utility and the total candidate utility
have logarithmic size linear in `m` and `nm`, respectively. Hence the
literal Lax query has an explicit polynomial-size bound. Machine
instructions that emit the query remain a separate proof obligation.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.RationalSizeBounds

/-- Coarse binary width of every rational datum in the Pareto LP. -/
def rationalParetoProgramHeightBitCap
    (n m L : ℕ) : ℕ :=
  20 + L + m * (L + 5) +
    n * (m * (L + 5) + 3) + m

/-- The dimension and datum-height expression for one encoded query. -/
def rationalParetoLaxQueryBitCap
    (n m L : ℕ) : ℕ :=
  let R := (m * 2 + (n * 2 + (n + 1))) + (n * m + 1)
  let S := n * m + 1
  R + S + 2 + (R * S + R + S) *
    (4 + 2 * rationalParetoProgramHeightBitCap n m L)

/-- Every intermediate rational height in the LP has the displayed
polynomial binary length. -/
theorem rationalParetoProgramHeight_size_le
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    Nat.size (rationalParetoProgramHeight v) ≤
      rationalParetoProgramHeightBitCap
        n m (rationalTableInputBits v) := by
  let L := rationalTableInputBits v
  let M := rationalParetoSourceHeight v
  let C := rationalParetoCandidateHeight v
  let T := rationalParetoTotalHeight v
  have hM : Nat.size M = L + 3 := by
    dsimp [M, rationalParetoSourceHeight,
      fixedAgentProductScaleM]
    rw [Nat.size_pow]
  have hCM := size_mul_le 2 M
  have hCpow := size_pow_le (2 * M) m
  have hC : Nat.size C ≤ m * (L + 5) + 1 := by
    have hTwo : Nat.size 2 = 2 := by decide
    have hBase : Nat.size (2 * M) ≤ L + 5 := by
      omega
    have hMult := Nat.mul_le_mul_left m hBase
    change Nat.size ((2 * M) ^ m) ≤ _
    exact hCpow.trans (Nat.add_le_add_right hMult 1)
  have hTC := size_mul_le 2 C
  have hTpow := size_pow_le (2 * C) n
  have hT : Nat.size T ≤
      n * (m * (L + 5) + 3) + 1 := by
    have hTwo : Nat.size 2 = 2 := by decide
    have hBase : Nat.size (2 * C) ≤
        m * (L + 5) + 3 := by
      omega
    have hMult := Nat.mul_le_mul_left n hBase
    change Nat.size ((2 * C) ^ n) ≤ _
    exact hTpow.trans (Nat.add_le_add_right hMult 1)
  have hAdd1 := size_add_le M C
  have hAdd2 := size_add_le (M + C) T
  have hAdd3 := size_add_le (M + C + T) m
  have hAdd4 := size_add_le (M + C + T + m) 3
  have hm := size_le_self m
  have hThree : Nat.size 3 = 2 := by decide
  change Nat.size (M + C + T + m + 3) ≤
    20 + L + m * (L + 5) + n * (m * (L + 5) + 3) + m
  omega

/-- Exact Lax input words for one candidate fit a displayed
polynomial in the original rational table's dimensions and bit size. -/
theorem rationalParetoLaxQuery_bitSize_le_cap
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    bitSize (encodeProgram (rationalParetoLaxProgram v A)) ≤
      rationalParetoLaxQueryBitCap
        n m (rationalTableInputBits v) := by
  have hSource := rationalParetoLaxProgram_bitSize_le v A
  have hHeight := rationalParetoProgramHeight_size_le v
  dsimp [rationalParetoLaxQueryBitCap]
  have hScale := Nat.mul_le_mul_left
    (((m * 2 + (n * 2 + (n + 1))) + (n * m + 1)) *
      (n * m + 1) +
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1)) +
      (n * m + 1)) (by omega :
        4 + 2 * Nat.size (rationalParetoProgramHeight v) ≤
          4 + 2 * rationalParetoProgramHeightBitCap
            n m (rationalTableInputBits v))
  dsimp only at hSource
  exact hSource.trans (Nat.add_le_add_left hScale _)

end FairDivision.FE
