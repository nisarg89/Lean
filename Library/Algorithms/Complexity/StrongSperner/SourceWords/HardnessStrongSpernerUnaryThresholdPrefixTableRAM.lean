import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdPrefixCopyRAM
import Mathlib.Tactic

/-!
# Full physical threshold-prefix copy into the decoder bank

This finite loop copies every threshold gate in ordinal order.  It
leaves the longer decoder bank filled up to the exact-count block.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdPrefixTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdPrefixCopyRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerDecoderBoolGateStoreRAM

def thresholdPrefixCopyBody : Com :=
  .seq copyUnaryThresholdPrefixGate
    (.seq
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      (.assign "parallel.gate.i"
        (.add (.var "parallel.gate.i")
          (.lit 1))))

def copyUnaryThresholdPrefixTable : Com :=
  .seq (.assign "parallel.gate.i" (.lit 0))
    (.while (.lt (.var "parallel.gate.i") (.var "unary.threshold.gate.limit")) thresholdPrefixCopyBody)

private def PrefixCopyInvariant
    (M : ℕ) (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  ρ.vars "parallel.gate.i" ≤
    unaryDecoderThresholdGates M ∧
    ρ.vars "unary.threshold.gate.limit" =
      unaryDecoderThresholdGates M ∧
    ρ.vars "raw.gate.i" =
      ρ.vars "parallel.gate.i" ∧
    LabelBoolGateArrays T ρ ∧
    DecoderBoolGatePrefixes Q
      (ρ.vars "parallel.gate.i") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem copyUnaryThresholdPrefixTable_spec
    (M B : ℕ) (hM : 2 ≤ M)
    (hB : 7 < B) (hInputB : M < B)
    (hThresholdB :
      unaryDecoderThresholdGates M < B)
    (hDecoderB : unaryDecoderGates M < B) :
    let T := unaryThresholdCircuit M
    let Q := unaryDecoderCircuit M hM
    Spec B
      (fun σ =>
        LabelBoolGateArrays T σ ∧
        σ.vars "unary.threshold.gate.limit" =
          unaryDecoderThresholdGates M ∧
        σ.vars "raw.gate.i" = 0 ∧
        DecoderBoolGatePrefixes Q 0 σ)
      copyUnaryThresholdPrefixTable
      (fun σ τ =>
        LabelBoolGateArrays T τ ∧
        DecoderBoolGatePrefixes Q
          (unaryDecoderThresholdGates M) τ ∧
        τ.vars "raw.gate.i" =
          unaryDecoderThresholdGates M ∧
        τ.vars "parallel.gate.i" =
          unaryDecoderThresholdGates M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((26 + 4) *
        unaryDecoderThresholdGates M + 6) := by
  dsimp
  intro σ ⟨hLabelσ, hLimitσ,
    hCursorσ, hPrefixσ⟩
  let T := unaryThresholdCircuit M
  let Q := unaryDecoderCircuit M hM
  let I := PrefixCopyInvariant M hM
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "parallel.gate.i" <
          unaryDecoderThresholdGates M)
      thresholdPrefixCopyBody
      (fun ρ θ => I θ ∧
        θ.vars "parallel.gate.i" =
          ρ.vars "parallel.gate.i" + 1)
      26 := by
    intro ρ ⟨⟨hLe, hLimitρ,
      hCursorρ, hLabelρ,
      hPrefixρ, hinρ, houtρ⟩,
      hlt⟩
    let k := ρ.vars "parallel.gate.i"
    let i : Fin
      (unaryDecoderThresholdGates M) :=
        ⟨k, hlt⟩
    obtain ⟨υ, rCopy, hLabelυ,
      hPrefixυ, hCursorυ,
      hParallelυ, hinυ, houtυ⟩ :=
      (copyUnaryThresholdPrefixGate_spec
        hM i hB hInputB
        hThresholdB hDecoderB)
        ρ ⟨hLabelρ, rfl, hCursorρ,
          hPrefixρ⟩
    change υ.vars "raw.gate.i" = k at hCursorυ
    change υ.vars "parallel.gate.i" = k at hParallelυ
    change DecoderBoolGatePrefixes Q (k + 1) υ at hPrefixυ
    have hNextB : k + 1 < B := by
      omega
    have eCursor :
        (Expr.var "raw.gate.i").evalB B υ =
          some k := by
      simpa [hCursorυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa [hCursorυ] using
            hlt.trans hThresholdB))
    have eNextCursor :
        (Expr.add (.var "raw.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCursor
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCursorυ,
            Bop.apply_add] using hNextB))
    let η := υ.setVar "raw.gate.i" (k + 1)
    have rCursor : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i")
            (.lit 1)))
        υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eNextCursor
    have hParallelη :
        η.vars "parallel.gate.i" = k := by
      simp [η, hParallelυ]
    have eParallel :
        (Expr.var "parallel.gate.i").evalB B η =
          some k := by
      simpa [hParallelη] using
        (evalB_var (B := B) (σ := η)
          (x := "parallel.gate.i")
          (by simpa [hParallelη] using
            hlt.trans hThresholdB))
    have eNextParallel :
        (Expr.add (.var "parallel.gate.i")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eParallel
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hParallelη,
            Bop.apply_add] using hNextB))
    let θ := η.setVar "parallel.gate.i"
      (k + 1)
    have rParallel : Run B
        (.assign "parallel.gate.i"
          (.add (.var "parallel.gate.i")
            (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNextParallel
    have rBody := rCopy.seq
      (rCursor.seq rParallel)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "unary.threshold.gate.limit"
            (by decide)]
        exact hLimitρ
      · simp [θ, η]
      · rcases hLabelυ with ⟨hk, ha0, ha1⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [θ, η] using hk
        · simpa [θ, η] using ha0
        · simpa [θ, η] using ha1
      · simpa [θ, η,
          DecoderBoolGatePrefixes]
          using hPrefixυ
      · simpa [θ, η, hinυ] using hinρ
      · simpa [θ, η, houtυ] using houtρ
    exact ⟨θ,
      by simpa [thresholdPrefixCopyBody]
        using rBody,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "parallel.gate.i" ≤
        unaryDecoderThresholdGates M :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.threshold.gate.limit" =
        unaryDecoderThresholdGates M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "parallel.gate.i"
    "unary.threshold.gate.limit"
    I (unaryDecoderThresholdGates M)
    26 hThresholdB hle hcount hstep
  have hpre : I
      (σ.setVar "parallel.gate.i" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, by simpa [Env.setVar] using hCursorσ,
      ?_, ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar,
        LabelBoolGateArrays] using hLabelσ
    · simpa [Env.setVar,
        DecoderBoolGatePrefixes]
        using hPrefixσ
  obtain ⟨τ, hr, hIτ,
    hParallelτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hCursorτ, hLabelτ,
      hPrefixτ, hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [copyUnaryThresholdPrefixTable]
      using hr,
    hLabelτ,
    by simpa [hParallelτ]
      using hPrefixτ,
    by simpa [hParallelτ]
      using hCursorτ,
    hParallelτ, hinτ, houtτ⟩

end StrongSpernerUnaryThresholdPrefixTableRAM
end FairDivision.FE.Hardness
