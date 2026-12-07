import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderOutputMapNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One fixed physical decoder-output map cell

The command computes a flat binary-input index and the corresponding
final decoder gate address, then inserts it in a separate map array.
The original StrongSperner gate append can later read this array with
a single indexed load.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderOutputMapCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerRawGateArraysRAM
open StrongSpernerParallelNumericGateArrays
open MarketTagArrayPrefix

def emitDecoderOutputMapCell : Com :=
  .seq
    (.assign "raw.gate.i"
      (.add
        (.mul (.var "unary.bitCount")
          (.var "unary.coordinate"))
        (.var "unary.bit")))
    (.seq
      (.assign "source.kind"
        (.add
          (.add
            (.add
              (.mul (.var "unary.decoderGateCount")
                (.var "unary.coordinate"))
              (.var "unary.outputBase"))
            (.mul (.var "unary.rowStride")
              (.var "unary.bit")))
          (.var "unary.M")))
      (.store "unary.decoderOutput"
        (.var "raw.gate.i")
        (.var "source.kind")))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

theorem emitDecoderOutputMapCell_spec
    {N M B : ℕ} (hM : 2 ≤ M)
    (coordinate : Fin N)
    (bit : Fin (Nat.size M))
    (hB : 7 < B)
    (hNBitsB : N * Nat.size M < B)
    (hBitsB : Nat.size M < B)
    (hCoordB : coordinate.val < B)
    (hBitB : bit.val < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hOutputBaseB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hStrideB : M + 1 < B)
    (hMB : M < B)
    (hIndexMulB :
      Nat.size M * coordinate.val < B)
    (hDecoderMulB :
      unaryDecoderGates M * coordinate.val < B)
    (hDecoderBaseB :
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M < B)
    (hBitStrideB : (M + 1) * bit.val < B)
    (hValueBeforeMB :
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B)
    (hValueB :
      decoderOutputAddress M coordinate.val
        bit.val < B) :
    let j := finProdFinEquiv (coordinate, bit)
    Spec B
      (fun σ =>
        σ.vars "unary.coordinate" = coordinate.val ∧
        σ.vars "unary.bit" = bit.val ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.outputBase" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        σ.vars "unary.M" = M ∧
        PrefixFilled (decoderOutputWords N M)
          (σ.arrs "unary.decoderOutput") j.val)
      emitDecoderOutputMapCell
      (fun σ τ =>
        PrefixFilled (decoderOutputWords N M)
          (τ.arrs "unary.decoderOutput")
          (j.val + 1) ∧
        τ.vars "raw.gate.i" = j.val ∧
        τ.vars "unary.coordinate" =
          coordinate.val ∧
        τ.vars "unary.bit" = bit.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      21 := by
  dsimp
  intro σ ⟨hCoordσ, hBitσ,
    hBitCountσ, hDecoderCountσ,
    hOutputBaseσ, hStrideσ,
    hMσ, hPrefixσ⟩
  let j := finProdFinEquiv (coordinate, bit)
  let index := Nat.size M * coordinate.val +
    bit.val
  let value := decoderOutputAddress M
    coordinate.val bit.val
  have hj : j.val = index := by
    simpa [j, index, Nat.add_comm]
      using (finProdFinEquiv_numeric
        coordinate bit)
  have hIndexB : index < B := by
    rw [← hj]
    exact j.isLt.trans hNBitsB
  have eIndexMul :
      (Expr.mul (.var "unary.bitCount")
        (.var "unary.coordinate")).evalB B σ =
          some (Nat.size M * coordinate.val) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar σ "unary.bitCount"
          (Nat.size M) hBitsB hBitCountσ)
        (evalVar σ "unary.coordinate"
          coordinate.val hCoordB hCoordσ)
        (by simpa only [hBitCountσ,
          hCoordσ, Bop.apply_mul]
          using hIndexMulB))
  have eIndex :
      (Expr.add
        (.mul (.var "unary.bitCount")
          (.var "unary.coordinate"))
        (.var "unary.bit")).evalB B σ =
          some index := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eIndexMul
        (evalVar σ "unary.bit" bit.val
          hBitB hBitσ)
        (by simpa only [hBitσ,
          Bop.apply_add]
          using hIndexB))
  let υ := σ.setVar "raw.gate.i" index
  have rIndex : Run B
      (.assign "raw.gate.i"
        (.add
          (.mul (.var "unary.bitCount")
            (.var "unary.coordinate"))
          (.var "unary.bit")))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      Run.assign eIndex
  have eDecoderMul :
      (Expr.mul
        (.var "unary.decoderGateCount")
        (.var "unary.coordinate")).evalB B υ =
          some (unaryDecoderGates M *
            coordinate.val) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar υ "unary.decoderGateCount"
          (unaryDecoderGates M) hDecoderB
          (by simp [υ, hDecoderCountσ]))
        (evalVar υ "unary.coordinate"
          coordinate.val hCoordB
          (by simp [υ, hCoordσ]))
        (by simpa only [Bop.apply_mul]
          using hDecoderMulB))
  have eDecoderBase :
      (Expr.add
        (.mul (.var "unary.decoderGateCount")
          (.var "unary.coordinate"))
        (.var "unary.outputBase")).evalB B υ =
          some (unaryDecoderGates M *
            coordinate.val +
            unaryDecoderThresholdGates M +
            unaryDecoderExactGates M) := by
    simpa only [Bop.apply_add, Nat.add_assoc] using
      (evalB_bin (op := .add) eDecoderMul
        (evalVar υ "unary.outputBase"
          (unaryDecoderThresholdGates M +
            unaryDecoderExactGates M)
          hOutputBaseB
          (by simp [υ, hOutputBaseσ]))
        (by simpa only [Bop.apply_add, Nat.add_assoc]
          using hDecoderBaseB))
  have eBitStride :
      (Expr.mul (.var "unary.rowStride")
        (.var "unary.bit")).evalB B υ =
          some ((M + 1) * bit.val) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar υ "unary.rowStride"
          (M + 1) hStrideB
          (by simp [υ, hStrideσ]))
        (evalVar υ "unary.bit" bit.val
          hBitB (by simp [υ, hBitσ]))
        (by simpa only [Bop.apply_mul]
          using hBitStrideB))
  have eBeforeM :
      (Expr.add
        (.add
          (.mul (.var "unary.decoderGateCount")
            (.var "unary.coordinate"))
          (.var "unary.outputBase"))
        (.mul (.var "unary.rowStride")
          (.var "unary.bit"))).evalB B υ =
          some (unaryDecoderGates M *
            coordinate.val +
            unaryDecoderThresholdGates M +
            unaryDecoderExactGates M +
            (M + 1) * bit.val) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eDecoderBase eBitStride
        (by simpa only [Bop.apply_add]
          using hValueBeforeMB))
  have eValue :
      (Expr.add
        (.add
          (.add
            (.mul (.var "unary.decoderGateCount")
              (.var "unary.coordinate"))
            (.var "unary.outputBase"))
          (.mul (.var "unary.rowStride")
            (.var "unary.bit")))
        (.var "unary.M")).evalB B υ =
          some value := by
    simpa only [Bop.apply_add, value, decoderOutputAddress] using
      (evalB_bin (op := .add) eBeforeM
        (evalVar υ "unary.M" M hMB
          (by simp [υ, hMσ]))
        (by simpa [value,
          decoderOutputAddress,
          Bop.apply_add] using hValueB))
  let θ := υ.setVar "source.kind" value
  have rValue : Run B
      (.assign "source.kind"
        (.add
          (.add
            (.add
              (.mul (.var "unary.decoderGateCount")
                (.var "unary.coordinate"))
              (.var "unary.outputBase"))
            (.mul (.var "unary.rowStride")
              (.var "unary.bit")))
          (.var "unary.M")))
      υ θ 12 := by
    simpa [θ, Expr.size] using
      Run.assign eValue
  have hPrefixθ : PrefixFilled
      (decoderOutputWords N M)
      (θ.arrs "unary.decoderOutput")
      j.val := by
    simpa [θ, υ, j] using hPrefixσ
  obtain ⟨τ, rStore, hPrefixτ,
    hCursorτ, hinτ, houtτ⟩ :=
    storeColumn_run B j.val value
      "unary.decoderOutput" "source.kind"
      (decoderOutputWords N M) θ
      (by simpa [decoderOutputWords_length]
        using hNBitsB)
      (by simpa [decoderOutputWords_length]
        using j.isLt)
      hValueB
      (by simpa only [j, value] using
        (decoderOutputWords_cell N M hM
          coordinate bit))
      (by simp [θ, υ, hj])
      (by simp [θ, value])
      hPrefixθ
  have hCoordτ : τ.vars "unary.coordinate" =
      coordinate.val := by
    rw [rStore.frame_var "unary.coordinate"
      (by decide)]
    simp [θ, υ, hCoordσ]
  have hBitτ : τ.vars "unary.bit" =
      bit.val := by
    rw [rStore.frame_var "unary.bit"
      (by decide)]
    simp [θ, υ, hBitσ]
  exact ⟨τ,
    by simpa [emitDecoderOutputMapCell]
      using rIndex.seq (rValue.seq rStore),
    hPrefixτ, hCursorτ,
    hCoordτ, hBitτ,
    by rw [hinτ]; simp [θ, υ],
    by rw [houtτ]; simp [θ, υ]⟩

end StrongSpernerDecoderOutputMapCellRAM
end FairDivision.FE.Hardness
