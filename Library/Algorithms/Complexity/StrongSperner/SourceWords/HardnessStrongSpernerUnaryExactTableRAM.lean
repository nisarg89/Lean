import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactPairRAM
import Mathlib.Tactic

/-!
# Counted physical exact-count gate bank

The finite loop emits two records for each count in `[0,M]`.  The
three-column prefix and public gate cursor end exactly at the first
output-bit OR-chain gate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryExactTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryExactPairRAM
open StrongSpernerUnaryGateNumeric
open StrongSpernerDecoderBoolGateStoreRAM

private def exactBase (M : ℕ) : ℕ :=
  unaryDecoderThresholdGates M

private def exactCursor (M count : ℕ) : ℕ :=
  exactBase M + 2 * count

def unaryExactTableBody : Com :=
  .seq emitUnaryExactPair
    (.assign "unary.count"
      (.add (.var "unary.count") (.lit 1)))

def emitUnaryExactTable : Com :=
  .seq (.assign "unary.count" (.lit 0))
    (.while (.lt (.var "unary.count") (.var "unary.count.limit")) unaryExactTableBody)

private def ExactInvariant
    (M : ℕ) (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryDecoderCircuit M hM
  ρ.vars "unary.count" ≤ M + 1 ∧
    ρ.vars "unary.count.limit" = M + 1 ∧
    ρ.vars "raw.gate.i" =
      exactCursor M (ρ.vars "unary.count") ∧
    DecoderBoolGatePrefixes Q
      (exactCursor M (ρ.vars "unary.count")) ρ ∧
    ρ.vars "unary.M" = M ∧
    ρ.vars "unary.lastRowBase" =
      M + 2 * ((M + 1) * M) ∧
    ρ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryExactTable_spec
    (M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B)
    (hInputB : M < B)
    (hLimitB : M + 1 < B)
    (hGateB : unaryDecoderGates M < B)
    (hBaseB : M + 2 * ((M + 1) * M) < B)
    (hExactB : unaryDecoderThresholdGates M < B)
    (hCountBounds : ∀ count : Fin (M + 1),
      2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val < B ∧
      M + 2 * ((M + 1) * M) +
        2 * count.val + 3 < B ∧
      unaryDecoderThresholdGates M +
        2 * count.val < B) :
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        σ.vars "unary.count.limit" = M + 1 ∧
        σ.vars "unary.M" = M ∧
        σ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "raw.gate.i" =
          unaryDecoderThresholdGates M ∧
        DecoderBoolGatePrefixes Q
          (unaryDecoderThresholdGates M) σ)
      emitUnaryExactTable
      (fun σ τ =>
        DecoderBoolGatePrefixes Q
          (unaryDecoderThresholdGates M +
            unaryDecoderExactGates M) τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M ∧
        τ.vars "unary.count" = M + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((334 + 4) * (M + 1) + 6) := by
  dsimp
  intro σ ⟨hLimitσ, hMσ,
    hBaseσ, hExactσ,
    hCursorσ, hPrefixσ⟩
  let Q := unaryDecoderCircuit M hM
  let I := ExactInvariant M hM σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.count" < M + 1)
      unaryExactTableBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.count" =
          ρ.vars "unary.count" + 1) 334 := by
    intro ρ ⟨⟨hCountLe, hLimitρ,
      hCursorρ, hPrefixρ,
      hMρ, hBaseρ, hExactρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "unary.count"
    let count : Fin (M + 1) := ⟨k, hlt⟩
    have hj : (unaryDecoderExactGate
        count 0).val = exactCursor M k := by
      rw [unaryDecoderExactGate_numeric]
      simp [exactCursor, exactBase, k, count]
    obtain ⟨hTwiceB, hSumB,
      hNextB, hExactArgB⟩ :=
      hCountBounds count
    obtain ⟨υ, rPair, hPrefixυ,
      hCursorυ, hCountυ,
      hinυ, houtυ⟩ :=
      (emitUnaryExactPair_spec hM count
        hB hInputB hGateB hBaseB
        hTwiceB hSumB hNextB
        hExactB hExactArgB)
        ρ ⟨by simpa [hj] using hCursorρ,
          hMρ, rfl, hBaseρ, hExactρ,
          by simpa [hj] using hPrefixρ⟩
    change υ.vars "unary.count" = k at hCountυ
    have hNextCountB : k + 1 < B := by
      omega
    have eCount :
        (Expr.var "unary.count").evalB B υ =
          some k := by
      simpa [hCountυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "unary.count")
          (by simpa [hCountυ] using
            hlt.trans hLimitB))
    have eNext :
        (Expr.add (.var "unary.count")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCount
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCountυ,
            Bop.apply_add] using hNextCountB))
    let θ := υ.setVar "unary.count" (k + 1)
    have rIncrement : Run B
        (.assign "unary.count"
          (.add (.var "unary.count") (.lit 1)))
        υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBoth := rPair.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · rw [rBoth.frame_var "unary.count.limit"
          (by decide)]
        exact hLimitρ
      · have hn : exactCursor M (k + 1) =
            exactCursor M k + 2 := by
          simp [exactCursor]; omega
        simpa [θ, hj, hn] using hCursorυ
      · have hn : exactCursor M (k + 1) =
            exactCursor M k + 2 := by
          simp [exactCursor]; omega
        simpa [θ, hj, hn,
          DecoderBoolGatePrefixes]
          using hPrefixυ
      · rw [rBoth.frame_var "unary.M"
          (by decide)]
        exact hMρ
      · rw [rBoth.frame_var "unary.lastRowBase"
          (by decide)]
        exact hBaseρ
      · rw [rBoth.frame_var "unary.exactBase"
          (by decide)]
        exact hExactρ
      · simpa [θ, hinυ] using hinρ
      · simpa [θ, houtυ] using houtρ
    exact ⟨θ,
      by simpa [unaryExactTableBody] using
        rBoth.mono (show (2 + 109 + 4 + 2 + 109 + 4) + 4 ≤ 334 by decide),
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.count" ≤ M + 1 :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.count.limit" = M + 1 :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.count" "unary.count.limit"
    I (M + 1) 334 hLimitB
    hle hcount hstep
  have hpre : I
      (σ.setVar "unary.count" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar, exactCursor,
        exactBase] using hCursorσ
    · simpa [Env.setVar,
        exactCursor, exactBase,
        DecoderBoolGatePrefixes]
        using hPrefixσ
    · simpa [Env.setVar] using hMσ
    · simpa [Env.setVar] using hBaseσ
    · simpa [Env.setVar] using hExactσ
  obtain ⟨τ, hr, hIτ, hCountτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, hCursorτ, hPrefixτ,
      _, _, _, hinτ, houtτ⟩
  have hEnd : exactCursor M (M + 1) =
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M := by
    simp [exactCursor, exactBase,
      unaryDecoderExactGates]; omega
  exact ⟨τ,
    by simpa [emitUnaryExactTable]
      using hr,
    by simpa [hCountτ, hEnd]
      using hPrefixτ,
    by simpa [hCountτ, hEnd]
      using hCursorτ,
    hCountτ, hinτ, houtτ⟩

end StrongSpernerUnaryExactTableRAM
end FairDivision.FE.Hardness
