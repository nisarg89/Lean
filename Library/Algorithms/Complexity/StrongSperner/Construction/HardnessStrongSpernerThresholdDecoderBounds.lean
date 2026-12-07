import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerThresholdDecoderScalarTransferRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerNumericBounds
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# One polynomial word margin for the physical unary decoder tables

Every finite-index arithmetic margin used by the short threshold bank,
full decoder bank, and output lookup table follows from one explicit
polynomial budget in N and M.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerThresholdDecoderBounds

open StrongSpernerThresholdDecoderScalarHandoffRAM
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerDecoderOutputMapNumeric

/-- The gate-count expression is polynomial in the public unary M.
The factor 10 leaves room for intermediate row arithmetic. -/
def decoderPhysicalWordBudget (N M : ℕ) : ℕ :=
  10 * (N + 1) * (unaryDecoderGates M + 1)

/-- A conventional cubic polynomial in the public dimensions
dominates the table word budget. -/
theorem decoderPhysicalWordBudget_poly
    (N M : ℕ) :
    decoderPhysicalWordBudget N M ≤
      70 * (N + 1) * (M + 1) ^ 2 := by
  have hSquare : 1 ≤ (M + 1) ^ 2 :=
    Nat.pow_pos (Nat.succ_pos M)
  have hGates :=
    StrongSpernerNumericBounds.decoderGates_le_six_square M
  have hPlus :
      unaryDecoderGates M + 1 ≤
        7 * (M + 1) ^ 2 := by
    nlinarith
  have hMul := Nat.mul_le_mul_left
    (10 * (N + 1)) hPlus
  calc
    decoderPhysicalWordBudget N M =
        10 * (N + 1) *
          (unaryDecoderGates M + 1) := rfl
    _ ≤ 10 * (N + 1) *
        (7 * (M + 1) ^ 2) := hMul
    _ = 70 * (N + 1) * (M + 1) ^ 2 := by ring

/-- The detailed physical table margins are all consequences of one
polynomial word bound. The Fin hypotheses provide exactly the
manuscript's threshold-row and coordinate ranges. -/
theorem decoderTableBounds_of_budget
    (N M B : ℕ)
    (hBudget : decoderPhysicalWordBudget N M < B) :
    DecoderTableBounds N M B := by
  let D := unaryDecoderGates M
  have hDThreshold :
      unaryDecoderThresholdGates M ≤ D := by
    dsimp [D, unaryDecoderGates]
    omega
  have hDExact :
      unaryDecoderExactGates M ≤ D := by
    dsimp [D, unaryDecoderGates]
    omega
  have hDOutputBase : outputBase M ≤ D := by
    dsimp [D, unaryDecoderGates, outputBase]
    omega
  have hMD : M ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    omega
  have hMapBaseD :
      unaryDecoderThresholdGates M + unaryDecoderExactGates M ≤ D := by
    simpa only [outputBase] using hDOutputBase
  have hSizeM : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hSizeD : Nat.size M ≤ D :=
    hSizeM.trans hMD
  have hBudgetD :
      10 * (N + 1) * (D + 1) < B := by
    simpa [decoderPhysicalWordBudget, D] using hBudget
  have hMajor :
      N * D + 5 * D + M + 10 < B := by
    have hnonneg : 0 ≤ N * D := Nat.zero_le _
    nlinarith [hBudgetD, hMD]
  have hDB : D < B := by omega
  have hNB : N < B := by
    have hDpos : 1 ≤ D + 1 := by omega
    have hn :
        N + 1 ≤ 10 * (N + 1) * (D + 1) := by
      nlinarith
    omega
  have hMPlusD : M + 1 ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    nlinarith
  have hTwicePlusD : 2 * (M + 1) ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderExactGates]
    omega
  have hLastProductD : (M + 1) * M ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    nlinarith
  have hLastTwiceD :
      2 * ((M + 1) * M) ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    nlinarith
  have hLastBaseD :
      M + 2 * ((M + 1) * M) ≤ D := by
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    nlinarith
  have hThresholdIndex
      (k r : Fin (M + 1)) :
      M + 2 * (M + 1) * k.val +
        2 * r.val + 1 ≤ D := by
    have hk : k.val ≤ M := by omega
    have hr : r.val ≤ M := by omega
    have hmul := Nat.mul_le_mul_left
      (2 * (M + 1)) hk
    dsimp [D, unaryDecoderGates,
      unaryDecoderThresholdGates]
    nlinarith
  have hBitProduct
      (bit : Fin (Nat.size M)) :
      (M + 1) * bit.val ≤ D := by
    have hbit : bit.val ≤ Nat.size M := by omega
    have hmul := Nat.mul_le_mul_left
      (M + 1) hbit
    have hblock :
        Nat.size M * (M + 1) ≤ D := by
      dsimp [D, unaryDecoderGates]
      omega
    exact (Nat.mul_le_mul_left _ hbit).trans
      (by simpa only [Nat.mul_comm (M + 1) (Nat.size M)] using hblock)
  have hCoordinateProduct
      (coordinate : Fin N) :
      D * coordinate.val ≤ N * D := by
    have hco : coordinate.val ≤ N := by omega
    simpa only [Nat.mul_comm D N] using Nat.mul_le_mul_left D hco
  have hBitCoordinate
      (coordinate : Fin N) :
      Nat.size M * coordinate.val ≤ N * D := by
    exact (Nat.mul_le_mul_right coordinate.val hSizeD).trans
      (hCoordinateProduct coordinate)
  refine {
    wordSeven := by omega
    input := by omega
    count := by omega
    thresholdStride := by omega
    threshold := hDThreshold.trans_lt hDB
    thresholdRows := ?_
    thresholdCells := ?_
    bit := by omega
    lastProduct := by omega
    lastTwice := by omega
    lastBase := by omega
    exact := hDExact.trans_lt hDB
    outputBaseBound := hDOutputBase.trans_lt hDB
    decoder := hDB
    exactCells := ?_
    outputCells := ?_
    coordinate := hNB
    mapLength := ?_
    mapBase := hMapBaseD.trans_lt hDB
    coordinateCells := ?_
    mapCells := ?_ }
  · intro k
    have hprevious := Nat.mul_le_mul_left
      (2 * (M + 1)) (Nat.sub_le k.val 1)
    have hcurrent := hThresholdIndex k ⟨0, by omega⟩
    dsimp [thresholdCurrentRowBase, thresholdPreviousRowBase] at ⊢
    dsimp at hcurrent
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro k r
    have hprevious := Nat.mul_le_mul_left
      (2 * (M + 1)) (Nat.sub_le k.val 1)
    have hcurrent := hThresholdIndex k r
    dsimp [thresholdCurrentRowBase, thresholdPreviousRowBase] at ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro count
    have hc : count.val ≤ M := Nat.le_of_lt_succ count.isLt
    have htwice : 2 * count.val ≤ D := by omega
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro bit count
    have hb := hBitProduct bit
    have hc : count.val ≤ M := Nat.le_of_lt_succ count.isLt
    have htwice : 2 * count.val ≤ D := by omega
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hmul := Nat.mul_le_mul_left N hSizeD
    omega
  · intro coordinate
    have hc := hCoordinateProduct coordinate
    have hb := hBitCoordinate coordinate
    change Nat.size M * coordinate.val < B ∧
      D * coordinate.val < B ∧
      D * coordinate.val + unaryDecoderThresholdGates M + unaryDecoderExactGates M < B
    exact ⟨by omega, by omega, by omega⟩
  · intro coordinate bit
    have hc := hCoordinateProduct coordinate
    have hb := hBitProduct bit
    change (M + 1) * bit.val < B ∧
      D * coordinate.val + unaryDecoderThresholdGates M +
        unaryDecoderExactGates M + (M + 1) * bit.val < B ∧
      D * coordinate.val + unaryDecoderThresholdGates M +
        unaryDecoderExactGates M + (M + 1) * bit.val + M < B
    exact ⟨by omega, by omega, by omega⟩

end StrongSpernerThresholdDecoderBounds
end FairDivision.FE.Hardness
