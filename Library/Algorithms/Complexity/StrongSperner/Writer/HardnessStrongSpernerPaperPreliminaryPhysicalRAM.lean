import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseToParallelBlockRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedParallelBlockRAM
import Mathlib.Tactic

/-!
# The exact preliminary paper circuit from physical descriptor banks

The general short-base-plus-parallel-block command is instantiated
with the boundary-corrected unary label circuit and the manuscript's
free/PURIFY input map. Its output is the preliminary circuit consumed
by the sorter and feedback stages.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPaperPreliminaryPhysicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseToParallelBlockRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerParallelSeparateBankRAM
open StrongSpernerCorrectedParallelBlockRAM
open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM

/-- One fixed command for the manuscript's entire preliminary
free/PURIFY and corrected Boolean label-stage gate table. -/
def producePaperPreliminaryDescriptors : Com :=
  produceBaseAndParallelBlock

/-- The physical preliminary descriptor bank is exactly the paper's
`freePurifyStrongSpernerCircuit`, with both array-size regimes and the
short-to-full prefix-copy cost made explicit. -/
theorem producePaperPreliminaryDescriptors_spec
    {N M gates q B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hBaseGatesB :
      (11 + (N * M) * 2) + (N * M) * q < B)
    (hinputs : (q + 1) * (N * M) < B)
    (hgates :
      (q + 1) * C.correctedUnaryGates < B)
    (hwhole :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
      9 * ((q + 1) * C.correctedUnaryGates) +
      8 < B)
    (hwires :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B)
    (houtputGates :
      ((11 + (N * M) * 2) +
        (N * M) * q) +
      ((q + 1) * C.correctedUnaryGates) * 9 < B) :
    let base := freePurifyCircuit N M q
    let Q := correctedParallelLabelCircuit C hM q
    let input := correctedParallelInputWire N M q
    let zero := purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M))
    let one := purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M))
    let baseWires :=
      (12 + (N * M) * 2) +
        (N * M) * (q * 2)
    let baseGates :=
      (11 + (N * M) * 2) +
        (N * M) * q
    let boolGates :=
      (q + 1) * C.correctedUnaryGates
    Spec B
      (fun σ =>
        BaseDescriptorArrays base σ ∧
        ParallelBoolGateArrays Q σ ∧
        σ.vars "base.gate.count" =
          baseGates ∧
        DescriptorPrefixes
          (freePurifyStrongSpernerCircuit
            C hM q) 0 σ ∧
        σ.vars "raw.gate.count" =
          boolGates ∧
        σ.vars "block.baseWires" =
          baseWires ∧
        (σ.arrs "block.previousWire").length =
          boolGates ∧
        σ.vars "block.zero" =
          (boolBlockWireCode
            baseWires boolGates
            (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode
            baseWires boolGates
            (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin ((q + 1) *
            (N * M)) =>
            (boolBlockWireCode
              baseWires boolGates
              (.inl (input a))).val) ∧
        σ.vars "block.slot.count" = 9)
      producePaperPreliminaryDescriptors
      (fun σ τ =>
        GateDescriptorArrays
          (freePurifyStrongSpernerCircuit
            C hM q) τ ∧
        τ.vars "source.gate.i" =
          baseGates + boolGates * 9 ∧
        τ.vars "raw.gate.i" = boolGates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((32 * baseGates + 6) +
        (((9 + 6 +
          (4 * resultSlotDecision.height + 2) +
          7 + 8) * boolGates + 6) +
        ((((boolBlockGateBudget + 12) * 9 + 6) +
          8) * boolGates + 6))) := by
  dsimp [producePaperPreliminaryDescriptors]
  simpa only [correctedParallel_block_circuit_eq]
    using (produceBaseAndParallelBlock_spec
      (freePurifyCircuit N M q)
      (correctedParallelLabelCircuit C hM q)
      (correctedParallelInputWire N M q)
      (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootZero N M)))
      (purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeRootOne N M)))
      hB hBaseGatesB hinputs hgates
      hwhole hwires houtputGates)

end StrongSpernerPaperPreliminaryPhysicalRAM
end FairDivision.FE.Hardness
