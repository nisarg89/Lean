import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPhysicalDescriptorsRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordFanoutReduction
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitWordWriterRAM
import Mathlib.Tactic

/-!
# Complete physical fanout word producer from raw descriptors

The raw descriptor bank and public raw dimensions feed one fixed
command that constructs every expanded descriptor and serializes the
exact constructive closed-circuit word from the separate closed bank.
The descriptor preparation is linear in raw gate count, and the full
word producer has an explicit quadratic RAM cost bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutPhysicalWordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open RAMArrayBankRename
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerCircuitWordWriterRAM
open StrongSpernerCircuitWriterPolynomial
open PureCircuitFanoutClosedStoreRAM
open PureCircuitFanoutPhysicalDescriptorsRAM

/-- The completed closed bank is the existing serializer's exact
source bank after the same six fixed name swaps. -/
theorem closedArrays_as_writer_input
    {n G : ℕ} (C : PureCircuit n G) (σ : Env)
    (h : ClosedDescriptorArrays C σ) :
    GateDescriptorArrays C (renameEnv closedBankSwap.symm σ) := by
  have hfield (f : DescriptorField) :
      (renameEnv closedBankSwap.symm σ).arrs f.arrayName = f.table C := by
    simpa only [renameEnv, Equiv.symm_symm, swap_descriptor_name] using h f
  exact ⟨hfield .tag0, hfield .tag1, hfield .arity,
    hfield .first, hfield .second, hfield .third⟩

def emitClosedCircuitWord : Com :=
  renameCom closedBankSwap emitPureCircuitWord

/-- The physical output is the exact public word, including both
self-delimiting dimension headers and every expanded gate record. -/
theorem emitClosedCircuitWord_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (hB : 3 < B) (hn : n < B) (hG : G < B) :
    Spec B
      (fun σ => σ.vars "source.wires" = n ∧
        σ.vars "source.gates" = G ∧
        σ.vars "source.gate.count" = G ∧
        ClosedDescriptorArrays C σ)
      emitClosedCircuitWord
      (fun σ τ => τ.out = σ.out ++ bitWords (pureCircuitBits C))
      (physicalWriterCost n G) := by
  intro σ ⟨hnσ, hGσ, hCountσ, hArraysσ⟩
  have hRenamed := rename_spec closedBankSwap (emitPureCircuitWord_spec C hB hn hG)
  obtain ⟨τ, rWriter, hOutput⟩ :=
    hRenamed σ ⟨hnσ, hGσ, hCountσ, closedArrays_as_writer_input C σ hArraysσ⟩
  exact ⟨τ, by simpa [emitClosedCircuitWord, physicalWriterCost] using rWriter,
    by simpa [renameEnv] using hOutput⟩

def produceFanoutWord : Com :=
  .seq produceClosedDescriptors emitClosedCircuitWord

def physicalFanoutWordCost {n gates : ℕ} (C : PureCircuit n gates) : ℕ :=
  descriptorCost n gates C.fanoutSlotCount +
    physicalWriterCost C.fanoutClosedWireCount C.fanoutClosedGateCount

/-- Full physical fanout closure and exact serialization. Every slot,
route, and expanded gate is computed from the raw descriptor bank. -/
theorem produceFanoutWord_spec
    {n gates B : ℕ} (C : PureCircuit n gates) (hC : C.ProducerWellFormed)
    (hB : 3 < B) (hWire : C.fanoutClosedWireCount < B)
    (hGate : C.fanoutClosedGateCount < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = gates ∧
        (σ.arrs "fanout.slotWire").length = C.fanoutSlotCount ∧
        (σ.arrs "fanout.firstSlot").length = gates ∧
        (σ.arrs "fanout.secondSlot").length = gates ∧
        (σ.arrs "fanout.current").length = n ∧
        (σ.arrs "fanout.predecessor").length = C.fanoutSlotCount ∧
        ClosedDescriptorPrefixes C.closedCircuit 0 σ)
      produceFanoutWord
      (fun σ τ => τ.out = σ.out ++ bitWords C.pureFanoutWord ∧ τ.inp = σ.inp)
      (physicalFanoutWordCost C) := by
  intro σ hPre
  obtain ⟨υ, rDescriptors, hClosedυ, hWiresυ, hGatesυ, hCountυ, hinυ, houtυ⟩ :=
    (produceClosedDescriptors_spec C hC hB hWire hGate) σ hPre
  obtain ⟨τ, rWriter, hOutput⟩ :=
    (emitClosedCircuitWord_spec C.closedCircuit hB hWire hGate)
      υ ⟨hWiresυ, hGatesυ, hCountυ, hClosedυ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [produceFanoutWord, physicalFanoutWordCost] using rDescriptors.seq rWriter
  · simpa [PureCircuit.pureFanoutWord, houtυ] using hOutput
  · rw [rWriter.frame_inp (by decide)]
    exact hinυ

/-- The complete physical fanout word producer, including all actual
array construction and serialization, has quadratic raw-gate cost. -/
theorem physicalFanoutWordCost_le_raw_square
    {n gates : ℕ} (C : PureCircuit n gates) (hC : C.ProducerWellFormed) :
    physicalFanoutWordCost C ≤ 21000 * (gates + 1) ^ 2 := by
  have hDescriptors := descriptorCost_le_raw_linear C hC
  have hWriter := physicalWriterCost_le_raw_square C hC
  have hSquare : gates + 1 ≤ (gates + 1) ^ 2 := by nlinarith
  unfold physicalFanoutWordCost
  nlinarith

end PureCircuitFanoutPhysicalWordRAM
end FairDivision.FE.Hardness
