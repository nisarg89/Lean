import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerDecoderOutputMapCellRAM
import Mathlib.Tactic

/-!
# One coordinate row of the physical decoder-output map

The fixed bit loop writes the output-gate addresses for every binary
bit of a selected coordinate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderOutputMapRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDecoderOutputMapCellRAM
open StrongSpernerDecoderOutputMapNumeric
open MarketTagArrayPrefix

def outputMapRowBody : Com :=
  .seq emitDecoderOutputMapCell
    (.assign "unary.bit"
      (.add (.var "unary.bit") (.lit 1)))

def emitDecoderOutputMapRow : Com :=
  .seq (.assign "unary.bit" (.lit 0))
    (.while (.lt (.var "unary.bit") (.var "unary.bit.limit")) outputMapRowBody)

private def RowInvariant
    (N M coordinate : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  ρ.vars "unary.bit" ≤ Nat.size M ∧
    ρ.vars "unary.bit.limit" = Nat.size M ∧
    ρ.vars "unary.coordinate" = coordinate ∧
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
      (Nat.size M * coordinate +
        ρ.vars "unary.bit") ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitDecoderOutputMapRow_spec
    {N M B : ℕ} (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 7 < B)
    (hNBitsB : N * Nat.size M < B)
    (hBitsB : Nat.size M < B)
    (hCoordB : coordinate.val < B)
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
    (hCellBounds : ∀ bit : Fin (Nat.size M),
      (M + 1) * bit.val < B ∧
      unaryDecoderGates M * coordinate.val +
        unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit.val < B ∧
      decoderOutputAddress M coordinate.val
        bit.val < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.bit.limit" = Nat.size M ∧
        σ.vars "unary.coordinate" = coordinate.val ∧
        σ.vars "unary.bitCount" = Nat.size M ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.outputBase" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        σ.vars "unary.M" = M ∧
        PrefixFilled (decoderOutputWords N M)
          (σ.arrs "unary.decoderOutput")
          (Nat.size M * coordinate.val))
      emitDecoderOutputMapRow
      (fun σ τ =>
        PrefixFilled (decoderOutputWords N M)
          (τ.arrs "unary.decoderOutput")
          (Nat.size M * (coordinate.val + 1)) ∧
        τ.vars "unary.coordinate" =
          coordinate.val ∧
        τ.vars "unary.bit" = Nat.size M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((25 + 4) * Nat.size M + 6) := by
  intro σ ⟨hBitLimitσ, hCoordσ,
    hBitCountσ, hDecoderσ,
    hOutputσ, hStrideσ,
    hMσ, hPrefixσ⟩
  let I := RowInvariant N M coordinate.val
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.bit" < Nat.size M)
      outputMapRowBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.bit" =
          ρ.vars "unary.bit" + 1) 25 := by
    intro ρ ⟨⟨hBitLe, hBitLimitρ,
      hCoordρ, hBitCountρ,
      hDecoderρ, hOutputρ,
      hStrideρ, hMρ,
      hPrefixρ, hinρ, houtρ⟩,
      hlt⟩
    let k := ρ.vars "unary.bit"
    let bit : Fin (Nat.size M) := ⟨k, hlt⟩
    obtain ⟨hBitStrideB, hBeforeMB,
      hValueB⟩ := hCellBounds bit
    have hIndex :
        (finProdFinEquiv
          (coordinate, bit)).val =
          Nat.size M * coordinate.val + k := by
      simpa [bit, Nat.add_comm] using
        (StrongSpernerParallelNumericGateArrays.finProdFinEquiv_numeric
          coordinate bit)
    obtain ⟨υ, rCell, hPrefixυ,
      _, hCoordυ, hBitυ,
      hinυ, houtυ⟩ :=
      (emitDecoderOutputMapCell_spec
        hM coordinate bit hB hNBitsB
        hBitsB hCoordB
        (hlt.trans hBitsB)
        hDecoderB hOutputBaseB
        hStrideB hMB hIndexMulB
        hDecoderMulB hDecoderBaseB
        hBitStrideB hBeforeMB
        hValueB)
        ρ ⟨hCoordρ, rfl, hBitCountρ,
          hDecoderρ, hOutputρ,
          hStrideρ, hMρ,
          by simpa [hIndex]
            using hPrefixρ⟩
    change υ.vars "unary.bit" = k at hBitυ
    have eBit :
        (Expr.var "unary.bit").evalB B υ =
          some k := by
      simpa [hBitυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.bit")
          (by simpa [hBitυ] using
            hlt.trans hBitsB))
    have eNext :
        (Expr.add (.var "unary.bit")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eBit
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hBitυ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "unary.bit" (k + 1)
    have rIncrement : Run B
        (.assign "unary.bit"
          (.add (.var "unary.bit")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rCell.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var "unary.bit.limit"
          (by decide)]
        exact hBitLimitρ
      · simpa [θ] using hCoordυ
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
      · simpa [θ, hIndex,
          Nat.add_assoc] using hPrefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [outputMapRowBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.bit" ≤ Nat.size M :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.bit.limit" =
        Nat.size M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.bit" "unary.bit.limit"
    I (Nat.size M) 25 hBitsB
    hle hcount hstep
  have hpre : I
      (σ.setVar "unary.bit" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hBitLimitσ
    · simpa [Env.setVar] using hCoordσ
    · simpa [Env.setVar] using hBitCountσ
    · simpa [Env.setVar] using hDecoderσ
    · simpa [Env.setVar] using hOutputσ
    · simpa [Env.setVar] using hStrideσ
    · simpa [Env.setVar] using hMσ
    · simpa [Env.setVar] using hPrefixσ
  obtain ⟨τ, hr, hIτ, hBitτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hCoordτ, _, _, _,
      _, _, hPrefixτ, hinτ, houtτ⟩
  have hNext : Nat.size M * coordinate.val +
      Nat.size M =
        Nat.size M * (coordinate.val + 1) := by
    ring
  exact ⟨τ,
    by simpa [emitDecoderOutputMapRow]
      using hr,
    by simpa [hBitτ, hNext]
      using hPrefixτ,
    hCoordτ, hBitτ, hinτ, houtτ⟩

end StrongSpernerDecoderOutputMapRowRAM
end FairDivision.FE.Hardness
