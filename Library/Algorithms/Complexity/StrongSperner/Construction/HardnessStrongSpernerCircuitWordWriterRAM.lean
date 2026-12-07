import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateTableWriterRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedSizeBudget
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Fixed complete restricted Pure-Circuit word writer

Given six typed descriptor arrays and the two dimension registers, this
single command writes the exact public Pure-Circuit word. It covers the
physical output phase after a producer has built the feedback/fanout
descriptors.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCircuitWordWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerGateWordWriterRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerGateTableWriterRAM

/-- One data-independent command for two dimension fields and the gate table. -/
def emitPureCircuitWord : Com :=
  .seq (emitWireField "source.wires")
    (.seq (emitWireField "source.gates") emitGateTable)

/-- Exact public word and polynomial RAM cost from prepared descriptors. -/
theorem emitPureCircuitWord_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (hB : 3 < B) (hnB : n < B) (hGB : G < B) :
    Spec B
      (fun σ =>
        σ.vars "source.wires" = n ∧
        σ.vars "source.gates" = G ∧
        σ.vars "source.gate.count" = G ∧
        GateDescriptorArrays C σ)
      emitPureCircuitWord
      (fun σ τ =>
        τ.out = σ.out ++ bitWords (pureCircuitBits C))
      ((40 * n.size + 24) +
        (40 * G.size + 24) +
        ((26 + gateWriterBudget n) * G + 6)) := by
  intro σ ⟨hn, hG, hcount, harr⟩
  obtain ⟨υ, hrN, houtN⟩ :=
    emitWireField_spec "source.wires" B n
      (by omega) hnB σ hn
  have hGυ : υ.vars "source.gates" = G := by
    rw [hrN.frame_var "source.gates" (by decide)]
    exact hG
  have hcountυ : υ.vars "source.gate.count" = G := by
    rw [hrN.frame_var "source.gate.count" (by decide)]
    exact hcount
  have harrυ : GateDescriptorArrays C υ := by
    have heq : υ.arrs = σ.arrs :=
      hrN.frame_arrs_eqOn (by decide)
    simpa [GateDescriptorArrays, heq] using harr
  obtain ⟨θ, hrG, houtG⟩ :=
    emitWireField_spec "source.gates" B G
      (by omega) hGB υ hGυ
  have hcountθ : θ.vars "source.gate.count" = G := by
    rw [hrG.frame_var "source.gate.count" (by decide)]
    exact hcountυ
  have harrθ : GateDescriptorArrays C θ := by
    have heq : θ.arrs = υ.arrs :=
      hrG.frame_arrs_eqOn (by decide)
    simpa [GateDescriptorArrays, heq] using harrυ
  obtain ⟨τ, hrTable, houtTable, _, _⟩ :=
    (emitGateTable_spec C hB hnB hGB) θ
      ⟨harrθ, hcountθ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitPureCircuitWord, Nat.add_assoc] using
      hrN.seq (hrG.seq hrTable)
  · change τ.out = σ.out ++ bitWords (pureCircuitBits C)
    rw [houtTable, houtG, houtN]
    simp [pureCircuitBits, bitWords,
      List.map_append, List.append_assoc]


end StrongSpernerCircuitWordWriterRAM

namespace StrongSpernerCircuitWriterPolynomial

open StrongSpernerGateWordWriterRAM

/-- Exact cost assigned to the fixed two-header/table writer. -/
def physicalWriterCost (w g : ℕ) : ℕ :=
  (40 * w.size + 24) + (40 * g.size + 24) +
    ((26 + gateWriterBudget w) * g + 6)

/-- The fanout circuit's own gate and wire bounds make the serializer
quadratic in the number of raw paper gates. -/
theorem physicalWriterCost_le_raw_square
    {w g : ℕ} (D : PureCircuit w g)
    (hD : D.ProducerWellFormed) :
    physicalWriterCost D.fanoutClosedWireCount
      D.fanoutClosedGateCount ≤
      20000 * (g + 1) ^ 2 := by
  have hw : D.fanoutClosedWireCount ≤ 8 * g + 2 :=
    (D.taggedCircuit_size_le_raw_gates hD).1
  have hg : D.fanoutClosedGateCount ≤ 5 * g + 2 :=
    (D.taggedCircuit_size_le_raw_gates hD).2
  have hsizeW : Nat.size D.fanoutClosedWireCount ≤
      D.fanoutClosedWireCount :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  have hsizeG : Nat.size D.fanoutClosedGateCount ≤
      D.fanoutClosedGateCount :=
    Lax109476Proofs.RationalSizeBounds.size_le_self _
  have hproduct :
      (26 + gateWriterBudget D.fanoutClosedWireCount) *
        D.fanoutClosedGateCount ≤
      (126 + 160 * (8 * g + 2)) * (5 * g + 2) := by
    unfold gateWriterBudget
    exact Nat.mul_le_mul
      (by omega) hg
  unfold physicalWriterCost
  calc
    _ ≤ (40 * (8 * g + 2) + 24) + (40 * (5 * g + 2) + 24) +
        ((126 + 160 * (8 * g + 2)) * (5 * g + 2) + 6) := by omega
    _ ≤ 20000 * (g + 1) ^ 2 := by nlinarith [Nat.zero_le g]

end StrongSpernerCircuitWriterPolynomial

end FairDivision.FE.Hardness
