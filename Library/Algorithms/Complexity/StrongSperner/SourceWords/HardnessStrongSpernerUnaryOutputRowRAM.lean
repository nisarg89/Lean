import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputGateRAM
import Mathlib.Tactic

/-!
# One counted OR-chain row for a binary output bit

The loop traverses counts `0,...,M` for a fixed bit and leaves the
cursor at the next bit row.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryOutputGateRAM
open StrongSpernerUnaryGateNumeric
open StrongSpernerDecoderBoolGateStoreRAM

def outputBase (M : ℕ) : ℕ :=
  unaryDecoderThresholdGates M +
    unaryDecoderExactGates M

def rowCursor (M bit count : ℕ) : ℕ :=
  outputBase M + (M + 1) * bit + count

def unaryOutputRowBody : Com :=
  .seq emitUnaryOutputGate
    (.seq
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      (.assign "unary.count"
        (.add (.var "unary.count") (.lit 1))))

def emitUnaryOutputRow : Com :=
  .seq (.assign "unary.count" (.lit 0))
    (.while (.lt (.var "unary.count") (.var "unary.count.limit")) unaryOutputRowBody)

private def OutputRowInvariant
    (M : ℕ) (hM : 2 ≤ M) (bit : ℕ)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryDecoderCircuit M hM
  ρ.vars "unary.count" ≤ M + 1 ∧
    ρ.vars "unary.count.limit" = M + 1 ∧
    ρ.vars "unary.bit" = bit ∧
    ρ.vars "raw.gate.i" =
      rowCursor M bit (ρ.vars "unary.count") ∧
    DecoderBoolGatePrefixes Q
      (rowCursor M bit
        (ρ.vars "unary.count")) ρ ∧
    ρ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M ∧
    ρ.vars "unary.outputBase" = outputBase M ∧
    ρ.vars "unary.rowStride" = M + 1 ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryOutputRow_spec
    (M B : ℕ) (hM : 2 ≤ M)
    (bit : Fin (Nat.size M))
    (hB : 7 < B)
    (hInputB : M < B)
    (hGateB : unaryDecoderGates M < B)
    (hBitB : bit.val < B)
    (hCountLimitB : M + 1 < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hOutputBaseB : outputBase M < B)
    (hCountBounds : ∀ count : Fin (M + 1),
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
        σ.vars "unary.count.limit" = M + 1 ∧
        σ.vars "unary.bit" = bit.val ∧
        σ.vars "raw.gate.i" =
          rowCursor M bit.val 0 ∧
        DecoderBoolGatePrefixes Q
          (rowCursor M bit.val 0) σ ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.outputBase" =
          outputBase M ∧
        σ.vars "unary.rowStride" = M + 1)
      emitUnaryOutputRow
      (fun σ τ =>
        DecoderBoolGatePrefixes Q
          (rowCursor M bit.val (M + 1)) τ ∧
        τ.vars "raw.gate.i" =
          rowCursor M bit.val (M + 1) ∧
        τ.vars "unary.count" = M + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((87 + 4) * (M + 1) + 6) := by
  dsimp
  intro σ ⟨hLimitσ, hBitσ,
    hCursorσ, hPrefixσ,
    hExactσ, hOutputσ,
    hStrideσ⟩
  let Q := unaryDecoderCircuit M hM
  let I := OutputRowInvariant M hM
    bit.val σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.count" < M + 1)
      unaryOutputRowBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.count" =
          ρ.vars "unary.count" + 1) 87 := by
    intro ρ ⟨⟨hCountLe, hLimitρ,
      hBitρ, hCursorρ,
      hPrefixρ, hExactρ,
      hOutputρ, hStrideρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "unary.count"
    let count : Fin (M + 1) := ⟨k, hlt⟩
    have hj : (unaryDecoderOutputGate
        bit count).val =
        rowCursor M bit.val k := by
      rw [unaryDecoderOutputGate_numeric]
      simp [rowCursor, outputBase,
        unaryDecoderExactGates, k, count, Nat.mul_comm]
    obtain ⟨hTwiceB, hExactSumB,
      hExactGateB, hBitStrideB,
      hPreviousSumB, hPreviousB⟩ :=
      hCountBounds count
    obtain ⟨υ, rGate, hPrefixυ,
      hCursorυ, hCountυ,
      hBitυ, hinυ, houtυ⟩ :=
      (emitUnaryOutputGate_spec hM bit count
        hB hInputB hGateB
        hBitB (hlt.trans hCountLimitB)
        hExactBaseB hOutputBaseB
        hCountLimitB hTwiceB
        hExactSumB hExactGateB
        hBitStrideB hPreviousSumB
        hPreviousB)
        ρ ⟨by simpa [hj] using hCursorρ,
          rfl, hBitρ, hExactρ,
          hOutputρ, hStrideρ,
          by simpa [hj] using hPrefixρ⟩
    have hNextCursorB :
        rowCursor M bit.val k + 1 < B := by
      have hjB :=
        (unaryDecoderOutputGate bit count).isLt
      rw [hj] at hjB
      omega
    have eCursor :
        (Expr.var "raw.gate.i").evalB B υ =
          some (rowCursor M bit.val k) := by
      simpa [hj, hCursorυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa [hj, hCursorυ] using
            (by omega :
              rowCursor M bit.val k < B)))
    have eNextCursor :
        (Expr.add (.var "raw.gate.i")
          (.lit 1)).evalB B υ =
            some (rowCursor M bit.val k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCursor
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hj, hCursorυ,
            Bop.apply_add] using
            hNextCursorB))
    let η := υ.setVar "raw.gate.i"
      (rowCursor M bit.val k + 1)
    have rCursor : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i")
            (.lit 1)))
        υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eNextCursor
    have hCountη : η.vars "unary.count" =
        k := by
      simp [η, hCountυ, count]
    have eCount :
        (Expr.var "unary.count").evalB B η =
          some k := by
      simpa [hCountη] using
        (evalB_var (B := B) (σ := η)
          (x := "unary.count")
          (by simpa [hCountη] using
            hlt.trans hCountLimitB))
    have eNextCount :
        (Expr.add (.var "unary.count")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCount
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCountη,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := η.setVar "unary.count" (k + 1)
    have rCount : Run B
        (.assign "unary.count"
          (.add (.var "unary.count")
            (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNextCount
    have rBody := rGate.seq
      (rCursor.seq rCount)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.count.limit" (by decide)]
        exact hLimitρ
      · rw [rBody.frame_var "unary.bit"
          (by decide)]
        exact hBitρ
      · simp [θ, η, rowCursor, Nat.add_assoc]
      · simpa [θ, η, rowCursor, Nat.add_assoc,
          hj, DecoderBoolGatePrefixes]
          using hPrefixυ
      · rw [rBody.frame_var
          "unary.exactBase" (by decide)]
        exact hExactρ
      · rw [rBody.frame_var
          "unary.outputBase" (by decide)]
        exact hOutputρ
      · rw [rBody.frame_var
          "unary.rowStride" (by decide)]
        exact hStrideρ
      · simpa [θ, η, hinυ] using hinρ
      · simpa [θ, η, houtυ] using houtρ
    exact ⟨θ,
      by simpa [unaryOutputRowBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.count" ≤ M + 1 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.count.limit" = M + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.count" "unary.count.limit"
    I (M + 1) 87 hCountLimitB
    hle hcount hstep
  have hpre : I
      (σ.setVar "unary.count" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar] using hBitσ
    · simpa [Env.setVar] using hCursorσ
    · simpa [Env.setVar,
        DecoderBoolGatePrefixes]
        using hPrefixσ
    · simpa [Env.setVar] using hExactσ
    · simpa [Env.setVar] using hOutputσ
    · simpa [Env.setVar] using hStrideσ
  obtain ⟨τ, hr, hIτ, hCountτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, hCursorτ,
      hPrefixτ, _, _, _,
      hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [emitUnaryOutputRow]
      using hr,
    by simpa [hCountτ] using hPrefixτ,
    by simpa [hCountτ] using hCursorτ,
    hCountτ, hinτ, houtτ⟩

end StrongSpernerUnaryOutputRowRAM
end FairDivision.FE.Hardness
