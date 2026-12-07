import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedDecoderBlockRAM
import Mathlib.Tactic

/-!
# All coordinate decoder blocks in the corrected label bank

The outer loop copies one complete decoder block per coordinate. It
leaves the final corrected unary circuit's three label columns filled
through the parallel-decoder prefix, ready for the original circuit
and four boundary gates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedDecoderTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedDecoderBlockRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerLabelBoolGateStoreRAM

def correctedDecoderTableBody : Com :=
  .seq copyCorrectedDecoderBlock
    (.assign "parallel.copy"
      (.add (.var "parallel.copy")
        (.lit 1)))

def copyCorrectedDecoderTable : Com :=
  .seq (.assign "parallel.copy" (.lit 0))
    (.while (.lt (.var "parallel.copy") (.var "parallel.copy.count")) correctedDecoderTableBody)

private def TableInvariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryDecoderCircuit M hM
  let P := C.unaryCorrectedLabelCircuit hM
  DecoderBoolGateArrays Q ρ ∧
    ρ.vars "parallel.copy" ≤ N ∧
    ρ.vars "parallel.copy.count" = N ∧
    ρ.vars "label.input.count" = M ∧
    ρ.vars "label.gate.count" =
      unaryDecoderGates M ∧
    LabelBoolGatePrefixes P
      (unaryDecoderGates M *
        ρ.vars "parallel.copy") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem copyCorrectedDecoderTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hN : N < B)
    (hMInput : M < B)
    (hDecoder : unaryDecoderGates M < B)
    (hNInput : N * M < B)
    (hNDecoder : N * unaryDecoderGates M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hShift : ∀
      (copy : Fin N)
      (i : Fin (unaryDecoderGates M)),
      M * copy.val < B ∧
      unaryDecoderGates M * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        M * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolFirstOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B ∧
      StrongSpernerRawGateArraysRAM.boolSecondOperand
        ((unaryDecoderCircuit M hM).gate i) +
        unaryDecoderGates M * copy.val < B) :
    let Q := unaryDecoderCircuit M hM
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        DecoderBoolGateArrays Q σ ∧
        σ.vars "parallel.copy.count" = N ∧
        σ.vars "label.input.count" = M ∧
        σ.vars "label.gate.count" =
          unaryDecoderGates M ∧
        (σ.arrs "label.kind").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg0").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg1").length =
          N * unaryDecoderGates M + gates + N * 4)
      copyCorrectedDecoderTable
      (fun σ τ =>
        DecoderBoolGateArrays Q τ ∧
        LabelBoolGatePrefixes P
          (N * unaryDecoderGates M) τ ∧
        τ.vars "parallel.copy" = N ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((58 * unaryDecoderGates M + 10) + 4) *
        N + 6) := by
  dsimp
  intro σ ⟨hDecoderσ, hCopyLimitσ,
    hInputCountσ, hGateCountσ,
    hLenKindσ, hLenArg0σ,
    hLenArg1σ⟩
  let Q := unaryDecoderCircuit M hM
  let P := C.unaryCorrectedLabelCircuit hM
  let I := TableInvariant C hM σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "parallel.copy" < N)
      correctedDecoderTableBody
      (fun ρ θ => I θ ∧
        θ.vars "parallel.copy" =
          ρ.vars "parallel.copy" + 1)
      (58 * unaryDecoderGates M + 10) := by
    intro ρ ⟨⟨hDecoderρ, hCopyLeρ,
      hCopyLimitρ, hInputCountρ,
      hGateCountρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "parallel.copy"
    let copy : Fin N := ⟨k, hlt⟩
    obtain ⟨υ, rBlock, hDecoderυ,
      hPrefixυ, hCopyυ, _,
      hinυ, houtυ⟩ :=
      (copyCorrectedDecoderBlock_spec
        C hM copy hB hMInput
        hDecoder hNInput hNDecoder
        hCorrected
        (copy.isLt.trans hN)
        (hShift copy))
        ρ ⟨hDecoderρ, rfl,
          hInputCountρ, hGateCountρ,
          hPrefixρ⟩
    change υ.vars "parallel.copy" = k at hCopyυ
    have hNextB : k + 1 < B := by
      omega
    have eCopy :
        (Expr.var "parallel.copy").evalB B υ =
          some k := by
      simpa [hCopyυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "parallel.copy")
          (by simpa [hCopyυ] using
            hlt.trans hN))
    have eNext :
        (Expr.add (.var "parallel.copy")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCopy
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCopyυ,
            Bop.apply_add] using hNextB))
    let θ := υ.setVar "parallel.copy" (k + 1)
    have rIncrement : Run B
        (.assign "parallel.copy"
          (.add (.var "parallel.copy")
            (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody := rBlock.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simpa [θ,
          DecoderBoolGateArrays] using hDecoderυ,
        by simp [θ]; omega,
        ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [rBody.frame_var
          "parallel.copy.count" (by decide)]
        exact hCopyLimitρ
      · rw [rBody.frame_var
          "label.input.count" (by decide)]
        exact hInputCountρ
      · rw [rBody.frame_var
          "label.gate.count" (by decide)]
        exact hGateCountρ
      · simpa [θ, k, Nat.mul_succ,
          LabelBoolGatePrefixes]
          using hPrefixυ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [correctedDecoderTableBody,
        Nat.mul_add, Nat.add_assoc]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "parallel.copy" ≤ N :=
    fun _ h => h.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "parallel.copy.count" = N :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "parallel.copy" "parallel.copy.count"
    I N (58 * unaryDecoderGates M + 10)
    hN hle hcount hstep
  have hPrefix0 : LabelBoolGatePrefixes P
      0 σ := by
    exact labelBoolGatePrefixes_zero P σ
      (by simpa [P,
        StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        StrongSpernerCircuit.unaryRawGates]
        using hLenKindσ)
      (by simpa [P,
        StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        StrongSpernerCircuit.unaryRawGates]
        using hLenArg0σ)
      (by simpa [P,
        StrongSpernerCircuit.unaryCorrectedLabelCircuit,
        StrongSpernerCircuit.unaryRawGates]
        using hLenArg1σ)
  have hpre : I
      (σ.setVar "parallel.copy" 0) := by
    refine ⟨?_, by simp [Env.setVar],
      ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [DecoderBoolGateArrays]
        using hDecoderσ
    · simpa [Env.setVar] using hCopyLimitσ
    · simpa [Env.setVar] using hInputCountσ
    · simpa [Env.setVar] using hGateCountσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hPrefix0
  obtain ⟨τ, hr, hIτ, hCopyτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨hDecoderτ, _, _, _, _,
      hPrefixτ, hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [copyCorrectedDecoderTable]
      using hr,
    hDecoderτ,
    by simpa [hCopyτ, Nat.mul_comm]
      using hPrefixτ,
    hCopyτ, hinτ, houtτ⟩

end StrongSpernerCorrectedDecoderTableRAM
end FairDivision.FE.Hardness
