import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderOutputMapRowRAM
import Mathlib.Tactic

/-!
# Complete physical map of binary source inputs to decoder gates

The outer loop visits coordinates in order and the inner loop visits
binary bits. The final array is exactly `decoderOutputWords N M`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderOutputMapTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDecoderOutputMapRowRAM
open StrongSpernerDecoderOutputMapNumeric
open MarketTagArrayPrefix

def outputMapTableBody : Com :=
  .seq emitDecoderOutputMapRow
    (.assign "unary.coordinate"
      (.add (.var "unary.coordinate")
        (.lit 1)))

def emitDecoderOutputMapTable : Com :=
  .seq (.assign "unary.coordinate" (.lit 0))
    (.while (.lt (.var "unary.coordinate") (.var "unary.coordinate.limit")) outputMapTableBody)

private def TableInvariant
    (N M : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "unary.coordinate" ≤ N ∧
    ρ.vars "unary.coordinate.limit" = N ∧
    ρ.vars "unary.bit.limit" = Nat.size M ∧
    ρ.vars "unary.bitCount" = Nat.size M ∧
    ρ.vars "unary.decoderGateCount" =
      unaryDecoderGates M ∧
    ρ.vars "unary.outputBase" =
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M ∧
    ρ.vars "unary.rowStride" = M + 1 ∧
    ρ.vars "unary.M" = M ∧
    PrefixFilled (decoderOutputWords N M)
      (ρ.arrs "unary.decoderOutput")
      (Nat.size M *
        ρ.vars "unary.coordinate") ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitDecoderOutputMapTable_spec
    (N M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hNB : N < B)
    (hNBitsB : N * Nat.size M < B)
    (hBitsB : Nat.size M < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hMB : M < B)
    (hCoordBounds : ∀ coordinate : Fin N,
      Nat.size M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hCellBounds : ∀
      (coordinate : Fin N)
      (bit : Fin (Nat.size M)),
      (M + 1) * bit.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B ∧
      decoderOutputAddress M coordinate.val
        bit.val < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.coordinate.limit" = N ∧
        σ.vars "unary.bit.limit" = Nat.size M ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.outputBase" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        σ.vars "unary.M" = M ∧
        (σ.arrs "unary.decoderOutput").length =
          N * Nat.size M)
      emitDecoderOutputMapTable
      (fun σ τ =>
        τ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        τ.vars "unary.coordinate" = N ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((((25 + 4) * Nat.size M + 6 +
        4 + 4) * N) + 6) := by
  intro σ ⟨hCoordLimitσ, hBitLimitσ,
    hBitCountσ, hDecoderσ,
    hOutputσ, hStrideσ,
    hMσ, hLengthσ⟩
  let I := TableInvariant N M σ.inp σ.out
  let rowCost := (25 + 4) * Nat.size M + 6
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.coordinate" < N)
      outputMapTableBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.coordinate" =
          ρ.vars "unary.coordinate" + 1)
      (rowCost + 4) := by
    intro ρ ⟨⟨hCoordLe, hCoordLimitρ,
      hBitLimitρ, hBitCountρ,
      hDecoderρ, hOutputρ,
      hStrideρ, hMρ,
      hPrefixρ, hinρ, houtρ⟩,
      hlt⟩
    let k := ρ.vars "unary.coordinate"
    let coordinate : Fin N := ⟨k, hlt⟩
    obtain ⟨hIndexMulB, hDecoderMulB,
      hDecoderBaseB⟩ :=
      hCoordBounds coordinate
    obtain ⟨υ, rRow, hPrefixυ,
      hCoordυ, _, hinυ, houtυ⟩ :=
      (emitDecoderOutputMapRow_spec
        hM coordinate hB hNBitsB
        hBitsB (hlt.trans hNB)
        hDecoderB hOutputBaseB
        hStrideB hMB hIndexMulB
        hDecoderMulB hDecoderBaseB
        (hCellBounds coordinate))
        ρ ⟨hBitLimitρ, rfl,
          hBitCountρ, hDecoderρ,
          hOutputρ, hStrideρ,
          hMρ, hPrefixρ⟩
    change υ.vars "unary.coordinate" = k at hCoordυ
    change PrefixFilled (decoderOutputWords N M)
      (υ.arrs "unary.decoderOutput") (Nat.size M * (k + 1)) at hPrefixυ
    have eCoord :
        (Expr.var "unary.coordinate").evalB B υ = some k := by
      simpa [hCoordυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.coordinate")
          (by simpa [hCoordυ] using
            hlt.trans hNB))
    have eNext :
        (Expr.add (.var "unary.coordinate")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCoord
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCoordυ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "unary.coordinate"
      (k + 1)
    have rIncrement : Run B
        (.assign "unary.coordinate"
          (.add (.var "unary.coordinate")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rRow.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.coordinate.limit" (by decide)]
        exact hCoordLimitρ
      · rw [rBody.frame_var "unary.bit.limit"
          (by decide)]
        exact hBitLimitρ
      · rw [rBody.frame_var "unary.bitCount"
          (by decide)]
        exact hBitCountρ
      · rw [rBody.frame_var
          "unary.decoderGateCount" (by decide)]
        exact hDecoderρ
      · rw [rBody.frame_var "unary.outputBase"
          (by decide)]
        exact hOutputρ
      · rw [rBody.frame_var "unary.rowStride"
          (by decide)]
        exact hStrideρ
      · rw [rBody.frame_var "unary.M"
          (by decide)]
        exact hMρ
      · simpa [θ] using hPrefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [outputMapTableBody,
        rowCost] using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.coordinate" ≤ N :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.coordinate.limit" = N :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.coordinate"
    "unary.coordinate.limit"
    I N (rowCost + 4) hNB
    hle hcount hstep
  have hPrefix0 : PrefixFilled
      (decoderOutputWords N M)
      (σ.arrs "unary.decoderOutput") 0 := by
    exact PrefixFilled.zero _ _
      (by simpa [decoderOutputWords_length]
        using hLengthσ)
  have hpre : I
      (σ.setVar "unary.coordinate" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hCoordLimitσ
    · simpa [Env.setVar] using hBitLimitσ
    · simpa [Env.setVar] using hBitCountσ
    · simpa [Env.setVar] using hDecoderσ
    · simpa [Env.setVar] using hOutputσ
    · simpa [Env.setVar] using hStrideσ
    · simpa [Env.setVar] using hMσ
    · simpa [Env.setVar] using hPrefix0
  obtain ⟨τ, hr, hIτ, hCoordτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, _, _, _,
      hPrefixτ, hinτ, houtτ⟩
  have hFull :
      τ.arrs "unary.decoderOutput" =
        decoderOutputWords N M := by
    exact PrefixFilled.finish _ _
      (by simpa [hCoordτ,
        decoderOutputWords_length, Nat.mul_comm]
        using hPrefixτ)
  exact ⟨τ,
    by simpa [emitDecoderOutputMapTable,
      rowCost] using hr,
    hFull, hCoordτ, hinτ, houtτ⟩

end StrongSpernerDecoderOutputMapTableRAM
end FairDivision.FE.Hardness
