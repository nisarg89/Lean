import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdInputRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Counted physical unary input-gate prefix

The first pass writes all `M` input records before entering the
threshold table. Both the local input cursor and public gate cursor
advance together.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdInputTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdInputRAM
open StrongSpernerLabelBoolGateStoreRAM

/-- One input record and both cursor increments. -/
def unaryThresholdInputBody : Com :=
  .seq emitUnaryThresholdInput
    (.seq
      (.assign "raw.gate.i"
        (.add (.var "raw.gate.i") (.lit 1)))
      (.assign "unary.input"
        (.add (.var "unary.input") (.lit 1))))

def emitUnaryThresholdInputs : Com :=
  .seq (.assign "unary.input" (.lit 0))
    (.while (.lt (.var "unary.input") (.var "unary.input.count")) unaryThresholdInputBody)

private def InputInvariant
    (M : ℕ) (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let Q := unaryThresholdCircuit M
  ρ.vars "unary.input" ≤ M ∧
    ρ.vars "unary.input.count" = M ∧
    ρ.vars "raw.gate.i" =
      ρ.vars "unary.input" ∧
    LabelBoolGatePrefixes Q
      (ρ.vars "unary.input") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem emitUnaryThresholdInputs_spec
    (M B : ℕ)
    (hB : 7 < B)
    (hM : M < B)
    (hgateB : unaryDecoderThresholdGates M < B) :
    let Q := unaryThresholdCircuit M
    Spec B
      (fun σ =>
        σ.vars "unary.input.count" = M ∧
        LabelBoolGatePrefixes Q 0 σ ∧
        σ.vars "raw.gate.i" = 0)
      emitUnaryThresholdInputs
      (fun σ τ =>
        LabelBoolGatePrefixes Q M τ ∧
        τ.vars "raw.gate.i" = M ∧
        τ.vars "unary.input" = M ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((15 + 8 + 4) * M + 6) := by
  dsimp
  intro σ ⟨hcountσ, hprefixσ, hcursorσ⟩
  let Q := unaryThresholdCircuit M
  let I := InputInvariant M σ.inp σ.out
  let P := 15 + 8
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "unary.input" < M)
      unaryThresholdInputBody
      (fun ρ θ => I θ ∧
        θ.vars "unary.input" =
          ρ.vars "unary.input" + 1) P := by
    intro ρ ⟨⟨hcursorLe, hcountρ,
      htargetρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "unary.input"
    let j : Fin M := ⟨k, hlt⟩
    obtain ⟨υ, hrGate, hprefixυ,
      htargetυ, hinυ, houtυ⟩ :=
      (emitUnaryThresholdInput_spec j
        hB hM hgateB)
        ρ ⟨htargetρ, rfl, hprefixρ⟩
    have hnextB : k + 1 < B := by omega
    have eCursor :
        (Expr.var "raw.gate.i").evalB B υ =
          some k := by
      change υ.vars "raw.gate.i" = k at htargetυ
      simpa only [htargetυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "raw.gate.i")
          (by simpa only [htargetυ] using
            hlt.trans hM))
    have eNext :
        (Expr.add (.var "raw.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eCursor
          (evalB_lit (by omega : 1 < B))
          (by simpa only [htargetυ,
            Bop.apply_add] using hnextB))
    let η := υ.setVar "raw.gate.i" (k + 1)
    have hrCursor : Run B
        (.assign "raw.gate.i"
          (.add (.var "raw.gate.i") (.lit 1)))
        υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eNext
    have hinputη : η.vars "unary.input" = k := by
      rw [hrCursor.frame_var "unary.input"
        (by decide),
        hrGate.frame_var "unary.input"
          (by decide)]
    have eInput :
        (Expr.var "unary.input").evalB B η =
          some k := by
      simpa [hinputη] using
        (evalB_var (B := B) (σ := η)
          (x := "unary.input")
          (by simpa [hinputη] using
            hlt.trans hM))
    have eNextInput :
        (Expr.add (.var "unary.input")
          (.lit 1)).evalB B η =
            some (k + 1) := by
      simpa only [Bop.apply_add] using
        (evalB_bin (op := .add) eInput
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hinputη,
            Bop.apply_add] using hnextB))
    let θ := η.setVar "unary.input" (k + 1)
    have hrInput : Run B
        (.assign "unary.input"
          (.add (.var "unary.input") (.lit 1)))
        η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNextInput
    have hrBoth := hrGate.seq
      (hrCursor.seq hrInput)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrBoth.frame_var "unary.input.count"
          (by decide)]
        exact hcountρ
      · simp [θ, η]
      · simpa [θ, η,
          LabelBoolGatePrefixes]
          using hprefixυ
      · simpa [θ, η, hinυ] using hinρ
      · simpa [θ, η, houtυ] using houtρ
    exact ⟨θ,
      by simpa [unaryThresholdInputBody, P]
        using hrBoth,
      hIθ, by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "unary.input" ≤ M :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "unary.input.count" = M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "unary.input" "unary.input.count"
      I M P hM hle hcount hstep
  have hpre : I
      (σ.setVar "unary.input" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, by simp [Env.setVar, hcursorσ],
      ?_, by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hcountσ
    · simpa [Env.setVar,
        LabelBoolGatePrefixes]
        using hprefixσ
  obtain ⟨τ, hr, hIτ, hcursorτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, htargetτ, hprefixτ,
      hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [emitUnaryThresholdInputs, P]
      using hr,
    by simpa [hcursorτ] using hprefixτ,
    by simpa [hcursorτ] using htargetτ,
    hcursorτ, hinτ, houtτ⟩

end StrongSpernerUnaryThresholdInputTableRAM
end FairDivision.FE.Hardness
