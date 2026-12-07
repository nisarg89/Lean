import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputRowRAM
import Mathlib.Tactic

/-!
# Counted physical output-bit table

The outer loop emits the `M+1`-cell OR chain for each of the
`Nat.size M` coordinate bits.  On exit the full decoder's three
columns are filled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryOutputRowRAM
open StrongSpernerDecoderBoolGateStoreRAM

def unaryOutputTableBody : Com :=
  .seq emitUnaryOutputRow
    (.assign "unary.bit"
      (.add (.var "unary.bit") (.lit 1)))

def emitUnaryOutputTable : Com :=
  .seq (.assign "unary.bit" (.lit 0))
    (.while (.lt (.var "unary.bit") (.var "unary.bit.limit")) unaryOutputTableBody)

private def OutputTableInvariant
    (M : ℕ) (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryDecoderCircuit M hM
  ρ.vars "unary.bit" ≤ Nat.size M ∧
    ρ.vars "unary.bit.limit" = Nat.size M ∧
    ρ.vars "raw.gate.i" =
      rowCursor M (ρ.vars "unary.bit") 0 ∧
    DecoderBoolGatePrefixes Q
      (rowCursor M (ρ.vars "unary.bit") 0) ρ ∧
    ρ.vars "unary.count.limit" = M + 1 ∧
    ρ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M ∧
    ρ.vars "unary.outputBase" = outputBase M ∧
    ρ.vars "unary.rowStride" = M + 1 ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryOutputTable_spec
    (M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hInputB : M < B)
    (hGateB : unaryDecoderGates M < B)
    (hBitLimitB : Nat.size M < B)
    (hCountLimitB : M + 1 < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hOutputBaseB : outputBase M < B)
    (hCellBounds : ∀
      (bit : Fin (Nat.size M))
      (count : Fin (M + 1)),
      2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val + 1 < B ∧
      (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val < B ∧
      outputBase M +
        (M + 1) * bit.val +
        (count.val - 1) < B) :
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        σ.vars "unary.bit.limit" = Nat.size M ∧
        σ.vars "unary.count.limit" = M + 1 ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.outputBase" = outputBase M ∧
        σ.vars "unary.rowStride" = M + 1 ∧
        σ.vars "raw.gate.i" = outputBase M ∧
        DecoderBoolGatePrefixes Q
          (outputBase M) σ)
      emitUnaryOutputTable
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderGates M ∧
        τ.vars "unary.bit" = Nat.size M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((((87 + 4) * (M + 1) + 6 + 4 + 4) *
        Nat.size M) + 6) := by
  dsimp
  intro σ ⟨hBitLimitσ, hCountLimitσ,
    hExactσ, hOutputσ,
    hStrideσ, hCursorσ,
    hPrefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let I := OutputTableInvariant M hM
    σ.inp σ.out
  let rowCost := (87 + 4) * (M + 1) + 6
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.bit" < Nat.size M)
      unaryOutputTableBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.bit" =
          ρ.vars "unary.bit" + 1)
      (rowCost + 4) := by
    intro ρ ⟨⟨hBitLe, hBitLimitρ,
      hCursorρ, hPrefixρ,
      hCountLimitρ, hExactρ,
      hOutputρ, hStrideρ,
      hinρ, houtρ⟩, hlt⟩
    let b := ρ.vars "unary.bit"
    let bit : Fin (Nat.size M) := ⟨b, hlt⟩
    obtain ⟨υ, rRow, hPrefixυ,
      hCursorυ, _, hinυ,
      houtυ⟩ :=
      (emitUnaryOutputRow_spec
        M B hM bit hB hInputB hGateB
        (hlt.trans hBitLimitB)
        hCountLimitB hExactBaseB
        hOutputBaseB
        (fun count => hCellBounds bit count))
        ρ ⟨hCountLimitρ, rfl,
          hCursorρ, hPrefixρ,
          hExactρ, hOutputρ, hStrideρ⟩
    change υ.vars "raw.gate.i" = rowCursor M b (M + 1) at hCursorυ
    change DecoderBoolGatePrefixes Q (rowCursor M b (M + 1)) υ at hPrefixυ
    have hBitυ : υ.vars "unary.bit" = b := by
      rw [rRow.frame_var "unary.bit"
        (by decide)]
    have eBit :
        (Expr.var "unary.bit").evalB B υ =
          some b := by
      simpa [hBitυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.bit")
          (by simpa [hBitυ] using
            hlt.trans hBitLimitB))
    have eNext :
        (Expr.add (.var "unary.bit")
          (.lit 1)).evalB B υ =
            some (b + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eBit
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hBitυ,
            Bop.apply_add] using
            (by omega : b + 1 < B)))
    let θ := υ.setVar "unary.bit" (b + 1)
    have rIncrement : Run B
        (.assign "unary.bit"
          (.add (.var "unary.bit")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rRow.seq rIncrement
    have hRowNext :
        rowCursor M b (M + 1) =
          rowCursor M (b + 1) 0 := by
      simp [rowCursor, Nat.mul_add, Nat.add_assoc]
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.bit.limit" (by decide)]
        exact hBitLimitρ
      · simpa [θ, hRowNext]
          using hCursorυ
      · simpa [θ, hRowNext,
          DecoderBoolGatePrefixes]
          using hPrefixυ
      · rw [rBody.frame_var
          "unary.count.limit" (by decide)]
        exact hCountLimitρ
      · rw [rBody.frame_var
          "unary.exactBase" (by decide)]
        exact hExactρ
      · rw [rBody.frame_var
          "unary.outputBase" (by decide)]
        exact hOutputρ
      · rw [rBody.frame_var
          "unary.rowStride" (by decide)]
        exact hStrideρ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [unaryOutputTableBody,
        rowCost] using rBody,
      hIθ, by simp [θ, b]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.bit" ≤ Nat.size M :=
    fun _ h => h.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "unary.bit.limit" = Nat.size M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.bit" "unary.bit.limit"
    I (Nat.size M) (rowCost + 4)
    hBitLimitB hle hlimit hstep
  have hpre : I
      (σ.setVar "unary.bit" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hBitLimitσ
    · simpa [Env.setVar, rowCursor]
        using hCursorσ
    · simpa [Env.setVar, rowCursor,
        DecoderBoolGatePrefixes]
        using hPrefixσ
    · simpa [Env.setVar] using hCountLimitσ
    · simpa [Env.setVar] using hExactσ
    · simpa [Env.setVar] using hOutputσ
    · simpa [Env.setVar] using hStrideσ
  obtain ⟨τ, hr, hIτ, hBitτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hCursorτ, hPrefixτ,
      _, _, _, _, hinτ, houtτ⟩
  have hEnd :
      rowCursor M (Nat.size M) 0 =
        unaryDecoderGates M := by
    simp [rowCursor, outputBase,
      unaryDecoderGates] <;> ring
  have hFull : DecoderBoolGateArrays Q τ :=
    decoderBoolGatePrefixes_finish Q τ
      (by simpa [hBitτ, hEnd]
        using hPrefixτ)
  exact ⟨τ,
    by simpa [emitUnaryOutputTable,
      rowCost] using hr,
    hFull,
    by simpa [hBitτ, hEnd]
      using hCursorτ,
    hBitτ, hinτ, houtτ⟩

end StrongSpernerUnaryOutputTableRAM
end FairDivision.FE.Hardness
