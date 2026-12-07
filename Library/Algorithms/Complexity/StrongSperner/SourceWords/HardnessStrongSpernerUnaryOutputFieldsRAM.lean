import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputAddressRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactOutputNumericFields
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed output-bit OR-chain record selector

The first cell is false when the zero count has no selected bit.
Otherwise the chain either adds the current exact-count gate or
copies the preceding OR gate.  The machine branches on numeric
`count = 0` and the extracted bit `= 1`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputFieldsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryExactOutputNumericFields

def putOutputRecord
    (kind : ℕ) (arg0 arg1 : Expr) : Com :=
  .seq (.assign "source.kind" (.lit kind))
    (.seq (.assign "source.arg0" arg0)
      (.assign "source.arg1" arg1))

def chooseUnaryOutputFields : Com :=
  .ite (.eq (.var "unary.count") (.lit 0))
    (.ite (.eq (.var "unary.bitValue") (.lit 1))
      (putOutputRecord 5
        (.var "unary.exactGate")
        (.var "unary.exactGate"))
      (putOutputRecord 1 (.lit 0) (.lit 0)))
    (.ite (.eq (.var "unary.bitValue") (.lit 1))
      (putOutputRecord 5
        (.var "unary.previous")
        (.var "unary.exactGate"))
      (putOutputRecord 5
        (.var "unary.previous")
        (.var "unary.previous")))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

theorem runRecord
    {B kind a b : ℕ} (σ : Env)
    (arg0 arg1 : Expr)
    (hkind : kind < B)
    (ha : arg0.evalB B
      (σ.setVar "source.kind" kind) = some a)
    (hb : arg1.evalB B
      ((σ.setVar "source.kind" kind).setVar
        "source.arg0" a) = some b)
    (hsize0 : arg0.size = 1)
    (hsize1 : arg1.size = 1) :
    ∃ τ, Run B
        (putOutputRecord kind arg0 arg1)
        σ τ 6 ∧
      τ.vars "source.kind" = kind ∧
      τ.vars "source.arg0" = a ∧
      τ.vars "source.arg1" = b ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let υ := σ.setVar "source.kind" kind
  let θ := υ.setVar "source.arg0" a
  let τ := θ.setVar "source.arg1" b
  have r0 : Run B
      (.assign "source.kind" (.lit kind))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit hkind)
  have haυ : arg0.evalB B υ = some a := by
    simpa [υ] using ha
  have r1 : Run B (.assign "source.arg0" arg0)
      υ θ 2 := by
    simpa [θ, hsize0, Expr.size]
      using Run.assign haυ
  have hbθ : arg1.evalB B θ = some b := by
    simpa [θ, υ] using hb
  have r2 : Run B (.assign "source.arg1" arg1)
      θ τ 2 := by
    simpa [τ, hsize1, Expr.size]
      using Run.assign hbθ
  exact ⟨τ, by simpa [putOutputRecord]
    using r0.seq (r1.seq r2),
    by simp [τ, θ, υ],
    by simp [τ, θ, υ],
    by simp [τ, θ, υ],
    by simp [τ, θ, υ],
    by simp [τ, θ, υ],
    by simp [τ, θ, υ]⟩

private theorem runLiteralFalse
    (B : ℕ) (hB : 7 < B) (σ : Env) :
    ∃ τ, Run B
      (putOutputRecord 1 (.lit 0) (.lit 0))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") = (1, 0, 0) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, ha, hb, harr,
    hin, hout⟩ :=
    runRecord (a := 0) (b := 0) σ (.lit 0) (.lit 0)
      (by omega : 1 < B)
      (by exact evalB_lit (by omega : 0 < B))
      (by exact evalB_lit (by omega : 0 < B))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, ha, hb],
    harr, hin, hout⟩

private theorem runFirstSet
    (B exact : ℕ)
    (hB : 7 < B) (hexact : exact < B)
    (σ : Env)
    (hσ : σ.vars "unary.exactGate" = exact) :
    ∃ τ, Run B
      (putOutputRecord 5
        (.var "unary.exactGate")
        (.var "unary.exactGate"))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (5, exact, exact) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, ha, hb, harr,
    hin, hout⟩ :=
    runRecord σ
      (.var "unary.exactGate")
      (.var "unary.exactGate")
      (by omega : 5 < B)
      (evalVar (σ.setVar "source.kind" 5)
        "unary.exactGate" exact hexact
        (by simp [hσ]))
      (evalVar
        ((σ.setVar "source.kind" 5).setVar
          "source.arg0" exact)
        "unary.exactGate" exact hexact
        (by simp [hσ]))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, ha, hb],
    harr, hin, hout⟩

private theorem runLaterSet
    (B previous exact : ℕ)
    (hB : 7 < B)
    (hprev : previous < B)
    (hexact : exact < B)
    (σ : Env)
    (hpσ : σ.vars "unary.previous" = previous)
    (heσ : σ.vars "unary.exactGate" = exact) :
    ∃ τ, Run B
      (putOutputRecord 5
        (.var "unary.previous")
        (.var "unary.exactGate"))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (5, previous, exact) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, ha, hb,
    harr, hin, hout⟩ :=
    runRecord σ
      (.var "unary.previous")
      (.var "unary.exactGate")
      (by omega : 5 < B)
      (evalVar (σ.setVar "source.kind" 5)
        "unary.previous" previous hprev
        (by simp [hpσ]))
      (evalVar
        ((σ.setVar "source.kind" 5).setVar
          "source.arg0" previous)
        "unary.exactGate" exact hexact
        (by simp [heσ]))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, ha, hb],
    harr, hin, hout⟩

private theorem runLaterCopy
    (B previous : ℕ)
    (hB : 7 < B)
    (hprev : previous < B)
    (σ : Env)
    (hpσ : σ.vars "unary.previous" = previous) :
    ∃ τ, Run B
      (putOutputRecord 5
        (.var "unary.previous")
        (.var "unary.previous"))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (5, previous, previous) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, ha, hb,
    harr, hin, hout⟩ :=
    runRecord σ
      (.var "unary.previous")
      (.var "unary.previous")
      (by omega : 5 < B)
      (evalVar (σ.setVar "source.kind" 5)
        "unary.previous" previous hprev
        (by simp [hpσ]))
      (evalVar
        ((σ.setVar "source.kind" 5).setVar
          "source.arg0" previous)
        "unary.previous" previous hprev
        (by simp [hpσ]))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, ha, hb],
    harr, hin, hout⟩

theorem chooseUnaryOutputFields_spec
    (M B count bit bitValue : ℕ)
    (hB : 7 < B)
    (hCountB : count < B)
    (hBitValueB : bitValue < B)
    (hExactB : unaryDecoderThresholdGates M +
      2 * count + 1 < B)
    (hPreviousB :
      unaryDecoderThresholdGates M +
        unaryDecoderExactGates M +
        (M + 1) * bit + (count - 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.count" = count ∧
        σ.vars "unary.bitValue" = bitValue ∧
        σ.vars "unary.exactGate" =
          unaryDecoderThresholdGates M +
            2 * count + 1 ∧
        σ.vars "unary.previous" =
          unaryDecoderThresholdGates M +
            unaryDecoderExactGates M +
            (M + 1) * bit + (count - 1))
      chooseUnaryOutputFields
      (fun σ τ =>
        (τ.vars "source.kind",
         τ.vars "source.arg0",
         τ.vars "source.arg1") =
          outputBitTriple M bit count
            (decide (bitValue = 1)) ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  intro σ ⟨hCountσ, hValueσ,
    hExactσ, hPreviousσ⟩
  let exact := unaryDecoderThresholdGates M +
    2 * count + 1
  let previous := unaryDecoderThresholdGates M +
    unaryDecoderExactGates M +
    (M + 1) * bit + (count - 1)
  have ec :
      (Cond.eq (.var "unary.count") (.lit 0)).evalB B σ = some (decide (count = 0)) :=
    evalB_condEq
      (evalVar σ "unary.count" count
        hCountB hCountσ)
      (evalB_lit (by omega : 0 < B))
  have ev :
      (Cond.eq (.var "unary.bitValue")
        (.lit 1)).evalB B σ =
          some (decide (bitValue = 1)) :=
    evalB_condEq
      (evalVar σ "unary.bitValue"
        bitValue hBitValueB hValueσ)
      (evalB_lit (by omega : 1 < B))
  by_cases hc : count = 0
  · by_cases hv : bitValue = 1
    · obtain ⟨τ, hr, htriple,
        harr, hin, hout⟩ :=
        runFirstSet B exact hB hExactB
          σ hExactσ
      have rInner : Run B
          (.ite (.eq (.var "unary.bitValue")
            (.lit 1))
            (putOutputRecord 5
              (.var "unary.exactGate")
              (.var "unary.exactGate"))
            (putOutputRecord 1
              (.lit 0) (.lit 0)))
          σ τ 16 := by
        exact (Run.ite_true
          (by simpa [hv] using ev)
          hr).mono (by simp [Cond.size] <;> omega)
      have rOuter : Run B chooseUnaryOutputFields
          σ τ 30 := by
        exact (Run.ite_true
          (by simpa [hc] using ec)
          rInner).mono
            (by simp [chooseUnaryOutputFields,
              Cond.size] <;> omega)
      exact ⟨τ, rOuter,
        by simpa [outputBitTriple, hc, hv,
          exact, htriple], harr, hin, hout⟩
    · obtain ⟨τ, hr, htriple,
        harr, hin, hout⟩ :=
        runLiteralFalse B hB σ
      have rInner : Run B
          (.ite (.eq (.var "unary.bitValue")
            (.lit 1))
            (putOutputRecord 5
              (.var "unary.exactGate")
              (.var "unary.exactGate"))
            (putOutputRecord 1
              (.lit 0) (.lit 0)))
          σ τ 16 := by
        exact (Run.ite_false
          (by simpa [hv] using ev)
          hr).mono (by simp [Cond.size] <;> omega)
      have rOuter : Run B chooseUnaryOutputFields
          σ τ 30 := by
        exact (Run.ite_true
          (by simpa [hc] using ec)
          rInner).mono
            (by simp [chooseUnaryOutputFields,
              Cond.size] <;> omega)
      exact ⟨τ, rOuter,
        by simpa [outputBitTriple, hc, hv,
          exact, htriple], harr, hin, hout⟩
  · by_cases hv : bitValue = 1
    · obtain ⟨τ, hr, htriple,
        harr, hin, hout⟩ :=
        runLaterSet B previous exact
          hB hPreviousB hExactB σ
          hPreviousσ hExactσ
      have rInner : Run B
          (.ite (.eq (.var "unary.bitValue")
            (.lit 1))
            (putOutputRecord 5
              (.var "unary.previous")
              (.var "unary.exactGate"))
            (putOutputRecord 5
              (.var "unary.previous")
              (.var "unary.previous")))
          σ τ 16 := by
        exact (Run.ite_true
          (by simpa [hv] using ev)
          hr).mono (by simp [Cond.size] <;> omega)
      have rOuter : Run B chooseUnaryOutputFields
          σ τ 30 := by
        exact (Run.ite_false
          (by simpa [hc] using ec)
          rInner).mono
            (by simp [chooseUnaryOutputFields,
              Cond.size] <;> omega)
      exact ⟨τ, rOuter,
        by simpa [outputBitTriple, hc, hv,
          exact, previous, htriple, unaryDecoderExactGates, Nat.mul_comm],
        harr, hin, hout⟩
    · obtain ⟨τ, hr, htriple,
        harr, hin, hout⟩ :=
        runLaterCopy B previous
          hB hPreviousB σ hPreviousσ
      have rInner : Run B
          (.ite (.eq (.var "unary.bitValue")
            (.lit 1))
            (putOutputRecord 5
              (.var "unary.previous")
              (.var "unary.exactGate"))
            (putOutputRecord 5
              (.var "unary.previous")
              (.var "unary.previous")))
          σ τ 16 := by
        exact (Run.ite_false
          (by simpa [hv] using ev)
          hr).mono (by simp [Cond.size] <;> omega)
      have rOuter : Run B chooseUnaryOutputFields
          σ τ 30 := by
        exact (Run.ite_false
          (by simpa [hc] using ec)
          rInner).mono
            (by simp [chooseUnaryOutputFields,
              Cond.size] <;> omega)
      exact ⟨τ, rOuter,
        by simpa [outputBitTriple, hc, hv,
          exact, previous, htriple, unaryDecoderExactGates, Nat.mul_comm],
        harr, hin, hout⟩

end StrongSpernerUnaryOutputFieldsRAM
end FairDivision.FE.Hardness
