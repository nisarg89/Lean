import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateFieldsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleSemantics

/-!
# Physical Pure-Circuit gate-record parser

One fixed command reads a two-bit gate tag and then exactly two or
three framed wire fields. Canonical source records establish the gate
register invariant needed by the gadget-edge writer. The separate
total-input guard handles malformed tags, indices, and trailing bits.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateRecordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM CircuitGateFieldsRAM
open CircuitGateTagRAM CircuitGateScheduleRAM

/-- A fixed parser for one canonical source gate record. -/
def readGateRecord : Com :=
  .seq readGateTag
    (.ite (.eq (.var "gate.kind") (.lit 0))
      readTwoWireFields readThreeWireFields)

/-- Exact cost of a canonical gate record. -/
def gateRecordCost {n : ℕ} : PureGate n → ℕ
  | .neg u v =>
      8 + 4 + wireFieldCost u.val + wireFieldCost v.val
  | .nor u v w =>
      8 + 4 + wireFieldCost u.val +
        wireFieldCost v.val + wireFieldCost w.val
  | .purify u v w =>
      8 + 4 + wireFieldCost u.val +
        wireFieldCost v.val + wireFieldCost w.val

private theorem tagCondition_true
    (B : ℕ) (σ : Env)
    (hB : 0 < B)
    (hkind : σ.vars "gate.kind" = 0) :
    (Cond.eq (.var "gate.kind") (.lit 0)).evalB B σ =
      some true := by
  simpa [hkind] using
    (evalB_condEq
      (evalB_var (B := B) (σ := σ) (x := "gate.kind")
        (by simpa only [hkind] using hB))
      (evalB_lit hB))

private theorem tagCondition_false
    (B k : ℕ) (σ : Env)
    (hB : k < B) (hzero : 0 < B)
    (hkind : σ.vars "gate.kind" = k)
    (hk : k ≠ 0) :
    (Cond.eq (.var "gate.kind") (.lit 0)).evalB B σ =
      some false := by
  simpa [hkind, hk] using
    (evalB_condEq
      (evalB_var (B := B) (σ := σ) (x := "gate.kind")
        (by simpa only [hkind] using hB))
      (evalB_lit hzero))

/-- The fixed parser recovers every genuine gate record and consumes
precisely that record. The word-bound premise covers all bounded wire
indices of the declared source circuit. -/
theorem readGateRecord_spec
    {n m B : ℕ} (g : Fin m) (gate : PureGate n)
    (tail : List ℕ)
    (hB : 3 < B)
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
      readGateRecord
      (fun σ τ =>
        GateRegisters g gate τ ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (gateRecordCost gate) := by
  cases gate with
  | neg u v =>
      intro σ ⟨hn, hsize, hg, hin⟩
      have hinTag : σ.inp =
          0 :: 0 ::
            (bitWords (pureWireIndexBits u) ++
              bitWords (pureWireIndexBits v) ++ tail) := by
        simpa [pureGateBits, bitWords, bitWord,
          List.map_append, List.append_assoc]
          using hin
      obtain ⟨υ, hrTag, hkind, hinυ, houtυ⟩ :=
        readGateTag_run B 0 0
          (bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++ tail)
          σ hB (by decide) (by decide) hinTag
      have hkind0 : υ.vars "gate.kind" = 0 := by
        simpa using hkind
      obtain ⟨τ, hrFields, hu, hv, hinτ, houtτ⟩ :=
        (readTwoWireFields_spec u v tail
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hSquare u.val u.isLt)
          (hSquare v.val v.isLt)) υ hinυ
      have hrBranch : Run B
          (.ite (.eq (.var "gate.kind") (.lit 0))
            readTwoWireFields readThreeWireFields)
          υ τ (4 + wireFieldCost u.val +
            wireFieldCost v.val) := by
        simpa [wireFieldCost, Nat.add_assoc] using
          (Run.ite_true
            (tagCondition_true B υ (by omega) hkind0)
            hrFields)
      have hpersistN : τ.vars "circuit.n" = n := by
        rw [hrFields.frame_var "circuit.n" (by decide),
          hrTag.frame_var "circuit.n" (by decide)]
        exact hn
      have hpersistSize : τ.vars "graph.size" =
          n + m * 4 := by
        rw [hrFields.frame_var "graph.size" (by decide),
          hrTag.frame_var "graph.size" (by decide)]
        exact hsize
      have hpersistG : τ.vars "gate.g" = g.val := by
        rw [hrFields.frame_var "gate.g" (by decide),
          hrTag.frame_var "gate.g" (by decide)]
        exact hg
      have hkindτ : τ.vars "gate.kind" = 0 := by
        rw [hrFields.frame_var "gate.kind" (by decide)]
        exact hkind0
      refine ⟨τ, ?_, ?_, hinτ, ?_⟩
      · simpa only [readGateRecord, gateRecordCost,
          ← Nat.add_assoc] using hrTag.seq hrBranch
      · exact ⟨hpersistN, hpersistSize,
          hpersistG, hkindτ, hu, hv⟩
      · exact houtτ.trans houtυ
  | nor u v w =>
      intro σ ⟨hn, hsize, hg, hin⟩
      have hinTag : σ.inp =
          0 :: 1 ::
            (bitWords (pureWireIndexBits u) ++
              bitWords (pureWireIndexBits v) ++
                bitWords (pureWireIndexBits w) ++ tail) := by
        simpa [pureGateBits, bitWords, bitWord,
          List.map_append, List.append_assoc]
          using hin
      obtain ⟨υ, hrTag, hkind, hinυ, houtυ⟩ :=
        readGateTag_run B 0 1
          (bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++ tail)
          σ hB (by decide) (by decide) hinTag
      have hkind1 : υ.vars "gate.kind" = 1 := by
        simpa using hkind
      obtain ⟨τ, hrFields, hu, hv, hw, hinτ, houtτ⟩ :=
        (readThreeWireFields_spec u v w tail
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hBinary w.val w.isLt)
          (hSquare u.val u.isLt)
          (hSquare v.val v.isLt)
          (hSquare w.val w.isLt)) υ hinυ
      have hrBranch : Run B
          (.ite (.eq (.var "gate.kind") (.lit 0))
            readTwoWireFields readThreeWireFields)
          υ τ (4 + wireFieldCost u.val +
            wireFieldCost v.val + wireFieldCost w.val) := by
        simpa [wireFieldCost, Nat.add_assoc] using
          (Run.ite_false
            (tagCondition_false B 1 υ
              (by omega) (by omega) hkind1 (by decide))
            hrFields)
      have hpersistN : τ.vars "circuit.n" = n := by
        rw [hrFields.frame_var "circuit.n" (by decide),
          hrTag.frame_var "circuit.n" (by decide)]
        exact hn
      have hpersistSize : τ.vars "graph.size" =
          n + m * 4 := by
        rw [hrFields.frame_var "graph.size" (by decide),
          hrTag.frame_var "graph.size" (by decide)]
        exact hsize
      have hpersistG : τ.vars "gate.g" = g.val := by
        rw [hrFields.frame_var "gate.g" (by decide),
          hrTag.frame_var "gate.g" (by decide)]
        exact hg
      have hkindτ : τ.vars "gate.kind" = 1 := by
        rw [hrFields.frame_var "gate.kind" (by decide)]
        exact hkind1
      refine ⟨τ, ?_, ?_, hinτ, ?_⟩
      · simpa only [readGateRecord, gateRecordCost,
          ← Nat.add_assoc] using hrTag.seq hrBranch
      · exact ⟨hpersistN, hpersistSize,
          hpersistG, hkindτ, hu, hv, hw⟩
      · exact houtτ.trans houtυ
  | purify u v w =>
      intro σ ⟨hn, hsize, hg, hin⟩
      have hinTag : σ.inp =
          1 :: 0 ::
            (bitWords (pureWireIndexBits u) ++
              bitWords (pureWireIndexBits v) ++
                bitWords (pureWireIndexBits w) ++ tail) := by
        simpa [pureGateBits, bitWords, bitWord,
          List.map_append, List.append_assoc]
          using hin
      obtain ⟨υ, hrTag, hkind, hinυ, houtυ⟩ :=
        readGateTag_run B 1 0
          (bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++ tail)
          σ hB (by decide) (by decide) hinTag
      have hkind2 : υ.vars "gate.kind" = 2 := by
        simpa using hkind
      obtain ⟨τ, hrFields, hu, hv, hw, hinτ, houtτ⟩ :=
        (readThreeWireFields_spec u v w tail
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hBinary w.val w.isLt)
          (hSquare u.val u.isLt)
          (hSquare v.val v.isLt)
          (hSquare w.val w.isLt)) υ hinυ
      have hrBranch : Run B
          (.ite (.eq (.var "gate.kind") (.lit 0))
            readTwoWireFields readThreeWireFields)
          υ τ (4 + wireFieldCost u.val +
            wireFieldCost v.val + wireFieldCost w.val) := by
        simpa [wireFieldCost, Nat.add_assoc] using
          (Run.ite_false
            (tagCondition_false B 2 υ
              (by omega) (by omega) hkind2 (by decide))
            hrFields)
      have hpersistN : τ.vars "circuit.n" = n := by
        rw [hrFields.frame_var "circuit.n" (by decide),
          hrTag.frame_var "circuit.n" (by decide)]
        exact hn
      have hpersistSize : τ.vars "graph.size" =
          n + m * 4 := by
        rw [hrFields.frame_var "graph.size" (by decide),
          hrTag.frame_var "graph.size" (by decide)]
        exact hsize
      have hpersistG : τ.vars "gate.g" = g.val := by
        rw [hrFields.frame_var "gate.g" (by decide),
          hrTag.frame_var "gate.g" (by decide)]
        exact hg
      have hkindτ : τ.vars "gate.kind" = 2 := by
        rw [hrFields.frame_var "gate.kind" (by decide)]
        exact hkind2
      refine ⟨τ, ?_, ?_, hinτ, ?_⟩
      · simpa only [readGateRecord, gateRecordCost,
          ← Nat.add_assoc] using hrTag.seq hrBranch
      · exact ⟨hpersistN, hpersistSize,
          hpersistG, hkindτ, hu, hv, hw⟩
      · exact houtτ.trans houtυ

end CircuitGateRecordRAM
end FairDivision.FE.Hardness
