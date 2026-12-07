import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateRecordRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitOneGateWriterRAM

/-!
# Bounded gate-register normalization

NEG records have no third wire field. A fixed conditional writes zero to
the unused `gate.w` register in that branch, making the common bounded
gate-writer invariant valid for all three gate kinds. The zero register
has no semantic role in the NEG gadget.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateRecordReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitGateRecordRAM CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- Complete gate reader with a defined unused third field for NEG. -/
def normalizeUnusedWire : Com :=
  .ite (.eq (.var "gate.kind") (.lit 0))
    (.assign "gate.w" (.lit 0)) .skip

def readGateRecordReady : Com :=
  .seq readGateRecord normalizeUnusedWire

/-- The physical reader ends with the exact and bounded shared
register invariant of the gadget writer. -/
theorem readGateRecordReady_spec
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (tail : List ℕ)
    (hB : 4 < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hSquare : ∀ k < n,
      k * k + k + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp = bitWords (pureGateBits gate) ++ tail)
      readGateRecordReady
      (fun σ τ =>
        GateWriterReady g gate τ ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (gateRecordCost gate + 6) := by
  intro σ hσ
  obtain ⟨υ, hrRead, hregsυ, hinυ, houtυ⟩ :=
    (readGateRecord_spec g gate tail
      (by omega) hBinary hSquare) σ hσ
  cases gate with
  | neg u v =>
      rcases hregsυ with
        ⟨hn, hsize, hg, hkind, hu, hv⟩
      have hcondition :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B υ =
            some true := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : υ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      have hzero : (Expr.lit 0).evalB B υ = some 0 :=
        evalB_lit (by omega)
      let τ := υ.setVar "gate.w" 0
      have hrAssign : Run B
          (.assign "gate.w" (.lit 0)) υ τ 2 := by
        simpa [τ, Expr.size] using
          (Run.assign hzero)
      have hrNormalize : Run B normalizeUnusedWire υ τ 6 := by
        simpa [normalizeUnusedWire] using
          (Run.ite_true hcondition hrAssign)
      have hpositive : 0 < n := by
        have := u.isLt
        omega
      have hregsτ : GateRegisters g (.neg u v) τ := by
        simpa [GateRegisters, τ, Env.setVar] using
          (show GateRegisters g (.neg u v) υ from
            ⟨hn, hsize, hg, hkind, hu, hv⟩)
      have hboundedτ : BoundedGateRegisters n m g τ := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [τ, Env.setVar] using hn
        · simpa [τ, Env.setVar] using hsize
        · simpa [τ, Env.setVar] using hg
        · simpa [τ, Env.setVar, hu] using u.isLt
        · simpa [τ, Env.setVar, hv] using v.isLt
        · simpa [τ, Env.setVar] using hpositive
      refine ⟨τ, ?_, ⟨hregsτ, hboundedτ⟩, ?_, ?_⟩
      · simpa [readGateRecordReady, Nat.add_assoc] using
          hrRead.seq hrNormalize
      · simpa [τ, Env.setVar] using hinυ
      · rw [hrNormalize.out_eq (by decide)]
        exact houtυ
  | nor u v w =>
      rcases hregsυ with
        ⟨hn, hsize, hg, hkind, hu, hv, hw⟩
      have hcondition :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B υ =
            some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : υ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      have hrNormalize : Run B normalizeUnusedWire υ υ 6 := by
        have hrFive : Run B normalizeUnusedWire υ υ 5 := by
          simpa [normalizeUnusedWire] using
            (Run.ite_false hcondition
              (Run.skip (B := B) (σ := υ)))
        exact hrFive.mono (by omega)
      have hbounded : BoundedGateRegisters n m g υ :=
        ⟨hn, hsize, hg,
          by simpa only [hu] using u.isLt,
          by simpa only [hv] using v.isLt,
          by simpa only [hw] using w.isLt⟩
      refine ⟨υ, ?_, ⟨⟨hn, hsize, hg, hkind,
        hu, hv, hw⟩, hbounded⟩, hinυ, ?_⟩
      · simpa [readGateRecordReady, Nat.add_assoc] using
          hrRead.seq hrNormalize
      · rw [hrNormalize.out_eq (by decide)]
        exact houtυ
  | purify u v w =>
      rcases hregsυ with
        ⟨hn, hsize, hg, hkind, hu, hv, hw⟩
      have hcondition :
          (Cond.eq (.var "gate.kind") (.lit 0)).evalB B υ =
            some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (by omega : υ.vars "gate.kind" < B))
            (evalB_lit (by omega : 0 < B)))
      have hrNormalize : Run B normalizeUnusedWire υ υ 6 := by
        have hrFive : Run B normalizeUnusedWire υ υ 5 := by
          simpa [normalizeUnusedWire] using
            (Run.ite_false hcondition
              (Run.skip (B := B) (σ := υ)))
        exact hrFive.mono (by omega)
      have hbounded : BoundedGateRegisters n m g υ :=
        ⟨hn, hsize, hg,
          by simpa only [hu] using u.isLt,
          by simpa only [hv] using v.isLt,
          by simpa only [hw] using w.isLt⟩
      refine ⟨υ, ?_, ⟨⟨hn, hsize, hg, hkind,
        hu, hv, hw⟩, hbounded⟩, hinυ, ?_⟩
      · simpa [readGateRecordReady, Nat.add_assoc] using
          hrRead.seq hrNormalize
      · rw [hrNormalize.out_eq (by decide)]
        exact houtυ

end CircuitGateRecordReadyRAM
end FairDivision.FE.Hardness
