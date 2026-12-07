import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactGateRAM
import Mathlib.Tactic

/-!
# Both physical slots for one exact unary count

The public gate cursor advances between the negation/constant gate
and the conjunction gate, while the count cursor stays fixed.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryExactPairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryExactGateRAM
open StrongSpernerUnaryGateNumeric
open StrongSpernerDecoderBoolGateStoreRAM

def emitUnaryExactPair : Com :=
  .seq (.assign "unary.slot" (.lit 0))
    (.seq emitUnaryExactGate
      (.seq
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
        (.seq (.assign "unary.slot" (.lit 1))
          (.seq emitUnaryExactGate
            (.assign "raw.gate.i"
              (.add (.var "raw.gate.i") (.lit 1)))))))

theorem emitUnaryExactPair_spec
    {M B : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1))
    (hB : 7 < B) (hInputB : M < B)
    (hGateB : unaryDecoderGates M < B)
    (hBaseB : M + 2 * ((M + 1) * M) < B)
    (hTwiceB : 2 * count.val < B)
    (hSumB : M + 2 * ((M + 1) * M) +
      2 * count.val < B)
    (hNextB : M + 2 * ((M + 1) * M) +
      2 * count.val + 3 < B)
    (hExactB : unaryDecoderThresholdGates M < B)
    (hExactArgB : unaryDecoderThresholdGates M +
      2 * count.val < B) :
    let Q := unaryDecoderCircuit M hM
    let j := unaryDecoderExactGate count 0
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = j.val ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.count" = count.val ∧
        σ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        DecoderBoolGatePrefixes Q j.val σ)
      emitUnaryExactPair
      (fun σ τ =>
        DecoderBoolGatePrefixes Q (j.val + 2) τ ∧
        τ.vars "raw.gate.i" = j.val + 2 ∧
        τ.vars "unary.count" = count.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + 109 + 4 + 2 + 109 + 4) := by
  dsimp
  intro σ ⟨hcursorσ, hMσ, hcountσ,
    hbaseσ, hexactσ, hprefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let j0 := unaryDecoderExactGate count 0
  let j1 := unaryDecoderExactGate count 1
  change σ.vars "raw.gate.i" = j0.val at hcursorσ
  change DecoderBoolGatePrefixes Q j0.val σ at hprefixσ
  have hj1 : j1.val = j0.val + 1 := by
    rw [unaryDecoderExactGate_numeric,
      unaryDecoderExactGate_numeric]
    omega
  have hnextB : j0.val + 2 < B := by
    have hj1B := j1.isLt.trans hGateB
    omega
  let σ0 := σ.setVar "unary.slot" 0
  have rSlot0 : Run B
      (.assign "unary.slot" (.lit 0))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  have hpre0 :
      σ0.vars "raw.gate.i" = j0.val ∧
      σ0.vars "unary.M" = M ∧
      σ0.vars "unary.count" = count.val ∧
      σ0.vars "unary.slot" = (0 : Fin 2).val ∧
      σ0.vars "unary.lastRowBase" =
        M + 2 * ((M + 1) * M) ∧
      σ0.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      DecoderBoolGatePrefixes Q j0.val σ0 := by
    refine ⟨by simp [σ0, hcursorσ],
      by simp [σ0, hMσ],
      by simp [σ0, hcountσ],
      by simp [σ0],
      by simp [σ0, hbaseσ],
      by simp [σ0, hexactσ],
      by simpa [σ0, DecoderBoolGatePrefixes]
        using hprefixσ⟩
  obtain ⟨υ, rGate0, hprefixυ,
    hcursorυ, hcountυ, _, hinυ,
    houtυ⟩ :=
    (emitUnaryExactGate_spec hM count
      (0 : Fin 2) hB hInputB
      hGateB hBaseB hTwiceB
      hSumB hNextB hExactB hExactArgB)
      σ0 hpre0
  change υ.vars "raw.gate.i" = j0.val at hcursorυ
  change DecoderBoolGatePrefixes Q (j0.val + 1) υ at hprefixυ
  have eNext0 :
      (Expr.add (.var "raw.gate.i")
        (.lit 1)).evalB B υ =
          some (j0.val + 1) := by
    have eCursor :
        (Expr.var "raw.gate.i").evalB B υ =
          some j0.val := by
      simpa [hcursorυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa [hcursorυ] using
            j0.isLt.trans hGateB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eCursor
        (evalB_lit (by omega : 1 < B))
        (by simpa only [hcursorυ,
          Bop.apply_add] using
          (by omega : j0.val + 1 < B)))
  let θ := υ.setVar "raw.gate.i"
    (j0.val + 1)
  have rCursor0 : Run B
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      υ θ 4 := by
    simpa [θ, Expr.size] using
      Run.assign eNext0
  let κ := θ.setVar "unary.slot" 1
  have rSlot1 : Run B
      (.assign "unary.slot" (.lit 1))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      Run.assign (evalB_lit (by omega : 1 < B))
  have rBefore1 := rSlot0.seq
    (rGate0.seq (rCursor0.seq rSlot1))
  have hpre1 :
      κ.vars "raw.gate.i" = j1.val ∧
      κ.vars "unary.M" = M ∧
      κ.vars "unary.count" = count.val ∧
      κ.vars "unary.slot" = (1 : Fin 2).val ∧
      κ.vars "unary.lastRowBase" =
        M + 2 * ((M + 1) * M) ∧
      κ.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      DecoderBoolGatePrefixes Q j1.val κ := by
    refine ⟨by simp [κ, θ, hj1],
      ?_, ?_, by simp [κ], ?_, ?_, ?_⟩
    · rw [rBefore1.frame_var "unary.M"
        (by decide)]
      exact hMσ
    · rw [rBefore1.frame_var "unary.count"
        (by decide)]
      exact hcountσ
    · rw [rBefore1.frame_var "unary.lastRowBase"
        (by decide)]
      exact hbaseσ
    · rw [rBefore1.frame_var "unary.exactBase"
        (by decide)]
      exact hexactσ
    · simpa [κ, θ, hj1,
        DecoderBoolGatePrefixes]
        using hprefixυ
  obtain ⟨ζ, rGate1, hprefixζ,
    hcursorζ, hcountζ, _, hinζ,
    houtζ⟩ :=
    (emitUnaryExactGate_spec hM count
      (1 : Fin 2) hB hInputB
      hGateB hBaseB hTwiceB
      hSumB hNextB hExactB hExactArgB)
      κ hpre1
  change ζ.vars "raw.gate.i" = j1.val at hcursorζ
  change DecoderBoolGatePrefixes Q (j1.val + 1) ζ at hprefixζ
  have eNext1 :
      (Expr.add (.var "raw.gate.i")
        (.lit 1)).evalB B ζ =
          some (j1.val + 1) := by
    have eCursor :
        (Expr.var "raw.gate.i").evalB B ζ =
          some j1.val := by
      simpa [hcursorζ] using
        (evalB_var (B := B) (σ := ζ)
          (x := "raw.gate.i")
          (by simpa [hcursorζ] using
            j1.isLt.trans hGateB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eCursor
        (evalB_lit (by omega : 1 < B))
        (by simpa only [hcursorζ,
          Bop.apply_add] using
          (by omega : j1.val + 1 < B)))
  let τ := ζ.setVar "raw.gate.i"
    (j1.val + 1)
  have rCursor1 : Run B
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      ζ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign eNext1
  have hcountτ : τ.vars "unary.count" =
      count.val := by
    rw [rCursor1.frame_var "unary.count"
      (by decide)]
    exact hcountζ
  exact ⟨τ,
    by simpa [emitUnaryExactPair] using
      rSlot0.seq
        (rGate0.seq (rCursor0.seq
          (rSlot1.seq (rGate1.seq
            rCursor1)))),
    by simpa [τ, hj1, j0, Nat.add_assoc,
      DecoderBoolGatePrefixes]
      using hprefixζ,
    by simp [τ, hj1, j0, Nat.add_assoc],
    hcountτ,
    by simp [τ, κ, θ, σ0,
      hinζ, hinυ],
    by simp [τ, κ, θ, σ0,
      houtζ, houtυ]⟩

end StrongSpernerUnaryExactPairRAM
end FairDivision.FE.Hardness
