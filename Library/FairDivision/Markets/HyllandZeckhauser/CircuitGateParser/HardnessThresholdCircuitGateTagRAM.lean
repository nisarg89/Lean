import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleBounds
import Lax808846Proofs.Reasoning

/-!
# Fixed two-bit Pure-Circuit gate-tag reader

The public codec assigns `00` to NEG, `01` to NOR, and `10` to
PURIFY. The physical reader stores the numerical tag 0, 1, or 2.
The caller rejects `11`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def readGateTag : Com :=
  .seq (.read "gate.tag0")
    (.seq (.read "gate.tag1")
      (.assign "gate.kind"
        (.add (.mul (.var "gate.tag0") (.lit 2))
          (.var "gate.tag1"))))

/-- Exact tag read with both source bits consumed and no output. -/
theorem readGateTag_run
    (B a b : ℕ) (tail : List ℕ) (σ : Env)
    (hB : 3 < B)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hin : σ.inp = a :: b :: tail) :
    ∃ τ, Run B readGateTag σ τ 8 ∧
      τ.vars "gate.kind" = 2 * a + b ∧
      τ.inp = tail ∧ τ.out = σ.out := by
  let υ : Env := { σ.setVar "gate.tag0" a with inp := b :: tail }
  have hr0 : Run B (.read "gate.tag0") σ υ 1 := by
    simpa [υ] using (Run.read hin)
  let θ : Env := { υ.setVar "gate.tag1" b with inp := tail }
  have hr1 : Run B (.read "gate.tag1") υ θ 1 := by
    simpa [θ, υ] using (Run.read (by rfl : υ.inp = b :: tail))
  have haθ : θ.vars "gate.tag0" = a := by
    simp [θ, υ, Env.setVar]
  have hbθ : θ.vars "gate.tag1" = b := by
    simp [θ, Env.setVar]
  have haEval :
      (Expr.var "gate.tag0").evalB B θ = some a := by
    simpa only [haθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "gate.tag0")
        (by simpa only [haθ] using
          (show a < B by omega)))
  have htwo : (Expr.lit 2).evalB B θ = some 2 :=
    evalB_lit (by omega)
  have hprod :
      (Expr.mul (.var "gate.tag0") (.lit 2)).evalB B θ =
        some (a * 2) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op:=.mul) haEval htwo
        (by simpa only [Bop.apply_mul] using
          (show a * 2 < B by omega)))
  have hbEval :
      (Expr.var "gate.tag1").evalB B θ = some b := by
    simpa only [hbθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "gate.tag1")
        (by simpa only [hbθ] using
          (show b < B by omega)))
  have hkind :
      (Expr.add (.mul (.var "gate.tag0") (.lit 2))
        (.var "gate.tag1")).evalB B θ =
          some (a * 2 + b) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op:=.add) hprod hbEval
        (by simpa only [Bop.apply_add] using
          (show a * 2 + b < B by omega)))
  let τ := θ.setVar "gate.kind" (a * 2 + b)
  have hrKind : Run B
      (.assign "gate.kind"
        (.add (.mul (.var "gate.tag0") (.lit 2))
          (.var "gate.tag1"))) θ τ 6 := by
    simpa [τ, Expr.size] using (Run.assign hkind)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [readGateTag, Nat.add_assoc] using
      (hr0.seq (hr1.seq hrKind))
  · simp [τ, Env.setVar, Nat.mul_comm]
  · rfl
  · rfl

/-- The three valid Boolean tags decode to their codec constructor
numbers. -/
theorem gateTag_codes :
    2 * 0 + 0 = 0 ∧
    2 * 0 + 1 = 1 ∧
    2 * 1 + 0 = 2 := by
  decide

end CircuitGateTagRAM
end FairDivision.FE.Hardness
