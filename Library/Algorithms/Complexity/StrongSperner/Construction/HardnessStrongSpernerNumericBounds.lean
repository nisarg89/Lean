import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPaperNumericSetupRAM
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# One polynomial word bound for the physical numeric setup

The copy-count and unary-decoder scalar routines request bounds on
intermediate word values. These follow from two public polynomial
quantities: the paper copy count and six times the square of `M+1`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerNumericBounds

/-- The exact decoder has at most six square-width blocks. -/
theorem decoderGates_le_six_square
    (M : ℕ) :
    unaryDecoderGates M ≤ 6 * (M + 1) ^ 2 := by
  let x := M + 1
  have hx : 1 ≤ x := by
    dsimp [x]
    omega
  have hMx : M ≤ x := by
    dsimp [x]
    omega
  have hxsq : x ≤ x ^ 2 := by
    calc
      x = x * 1 := by omega
      _ ≤ x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 2 := by ring
  have hBits : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hBitMul : Nat.size M * x ≤ x ^ 2 := by
    calc
      Nat.size M * x ≤ M * x :=
        Nat.mul_le_mul_right _ hBits
      _ ≤ x * x := Nat.mul_le_mul_right _ hMx
      _ = x ^ 2 := by ring
  have hMSq : M ≤ x ^ 2 := hMx.trans hxsq
  have hExact : 2 * x ≤ 2 * x ^ 2 :=
    Nat.mul_le_mul_left _ hxsq
  dsimp [x] at hBitMul hMSq hExact
  dsimp [unaryDecoderGates,
    unaryDecoderThresholdGates,
    unaryDecoderExactGates]
  nlinarith

/-- A single square budget implies every bounded arithmetic premise
of the fixed decoder-count program. -/
theorem decoderCount_all_bounds
    (B M : ℕ)
    (hB : 2 < B)
    (hBudget : 6 * (M + 1) ^ 2 < B) :
    M < B ∧
    M + 1 < B ∧
    (M + 1) * (M + 1) < B ∧
    2 * ((M + 1) * (M + 1)) < B ∧
    unaryDecoderThresholdGates M < B ∧
    unaryDecoderExactGates M < B ∧
    Nat.size M < B ∧
    Nat.size M * (M + 1) < B ∧
    unaryDecoderThresholdGates M +
      unaryDecoderExactGates M < B ∧
    unaryDecoderGates M < B := by
  have hDecoder :=
    (decoderGates_le_six_square M).trans_lt
      hBudget
  have hBits : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hMPlus : M + 1 ≤
      (M + 1) ^ 2 := by
    have hp : 1 ≤ M + 1 := by omega
    calc
      M + 1 = (M + 1) * 1 := by omega
      _ ≤ (M + 1) * (M + 1) :=
        Nat.mul_le_mul_left _ hp
      _ = (M + 1) ^ 2 := by ring
  have hThreshold :
      unaryDecoderThresholdGates M ≤
        unaryDecoderGates M := by
    dsimp [unaryDecoderGates]
    omega
  have hExact :
      unaryDecoderExactGates M ≤
        unaryDecoderGates M := by
    dsimp [unaryDecoderGates]
    omega
  have hBoth :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M ≤
          unaryDecoderGates M := by
    dsimp [unaryDecoderGates]
    omega
  have hBitBlock : Nat.size M * (M + 1) ≤
      unaryDecoderGates M := by
    dsimp [unaryDecoderGates]
    omega
  have hSquare : (M + 1) ^ 2 ≤
      unaryDecoderThresholdGates M := by
    dsimp [unaryDecoderThresholdGates]
    nlinarith
  have hTwiceSquare : 2 * (M + 1) ^ 2 ≤
      unaryDecoderThresholdGates M := by
    dsimp [unaryDecoderThresholdGates]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · nlinarith
  · nlinarith
  · exact hThreshold.trans_lt hDecoder
  · exact hExact.trans_lt hDecoder
  · omega
  · exact hBitBlock.trans_lt hDecoder
  · exact hBoth.trans_lt hDecoder
  · exact hDecoder

/-- The large paper copy count dominates all small products used by
the fixed count routine on the manuscript's promised dimensions. -/
theorem paperCount_all_bounds
    (B N M : ℕ)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hB : 3 < B)
    (hK : paperCopyCount N M < B) :
    N < B ∧ M < B ∧ N * M < B ∧
      3 * (N * M) < B ∧
      2 * (N * M) < B := by
  have hNleNM : N ≤ N * M := by
    calc
      N = N * 1 := by omega
      _ ≤ N * M :=
        Nat.mul_le_mul_left _ (by omega)
  have hMleNM : M ≤ N * M := by
    calc
      M = 1 * M := by omega
      _ ≤ N * M :=
        Nat.mul_le_mul_right _ (by omega)
  have hNMleThree : N * M ≤ 3 * (N * M) := by
    omega
  have hThreeLeK :
      3 * (N * M) ≤ paperCopyCount N M := by
    unfold paperCopyCount
    calc
      3 * (N * M) =
          (3 * (N * M)) * 1 := by omega
      _ ≤ (3 * (N * M)) * M :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 3 * N * M * M := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    omega

end StrongSpernerNumericBounds
end FairDivision.FE.Hardness
