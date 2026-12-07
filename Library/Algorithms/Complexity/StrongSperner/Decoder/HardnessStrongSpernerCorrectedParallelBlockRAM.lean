import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapTableRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockWordRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGateTableRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockPipelineRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockResultTableRAM
import Algorithms.Complexity.StrongSperner.BooleanBlocks.HardnessStrongSpernerGenericBoolBlockTableRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConcreteLabelAssembly
import Mathlib.Tactic

/-!
# Physical Boolean-block stage of the corrected parallel paper circuit

The physical macro producer must be applied to the boundary-corrected
unary-label circuit at every purified copy. Applying it directly to
`C.circuit` would omit the unary decoder, boundary correction, and
parallel copies. The generic RAM producer below is instantiated at
that exact circuit. Its gate-memory and input-wire-map producers
provide its input arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedParallelBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerGenericBoolGateMemory
open StrongSpernerGenericBoolBlockResultAddressRAM
open StrongSpernerGenericBoolBlockResultTableRAM
open StrongSpernerGenericBoolBlockTableRAM
open StrongSpernerBoolBlockResultTableRAM
open StrongSpernerBoolResultSlotRAM
open StrongSpernerBoolBlockSlotsRAM
open StrongSpernerBoolBlockTableRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerGateDescriptorRAM

/-- The Boolean gate array that is actually simulated by the paper's
nine-gate Pure-Circuit blocks. -/
def correctedParallelLabelCircuit
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    FairDivision.FE.BoolCircuit
      ((q + 1) * (N * M)) ((q + 1) * N)
      ((q + 1) * C.correctedUnaryGates) :=
  parallelBoolCircuit (q + 1)
    (C.unaryCorrectedLabelCircuit hM)

/-- The base-wire address for a copied unary input, in the same
finite-product order used by `parallelBoolCircuit`. -/
def correctedParallelInputWire
    (N M q : ℕ)
    (ix : Fin ((q + 1) * (N * M))) :
    Fin ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) :=
  let pair : Fin (q + 1) × Fin (N * M) :=
    finProdFinEquiv.symm ix
  freePurifyCopyWire
    (finProdFinEquiv.symm pair.2) pair.1

/-- Exact definitional handoff from the generic block constructor to
the corrected paper label stage. -/
theorem correctedParallel_block_circuit_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    boolBlockRawCircuit
      (freePurifyCircuit N M q)
      (correctedParallelLabelCircuit C hM q)
      (correctedParallelInputWire N M q)
      (purifyChainWireCode (12 + (N * M) * 2)
        N M q (.inl (freeRootZero N M)))
      (purifyChainWireCode (12 + (N * M) * 2)
        N M q (.inl (freeRootOne N M))) =
      freePurifyStrongSpernerCircuit C hM q := by
  rfl

/-- The fixed previous-result pass on the corrected parallel gate
array. No semantic oracle for gate values is used by this pass. -/
theorem correctedParallel_previousWireTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hB : 9 < B)
    (hinputs : (q + 1) * (N * M) < B)
    (hgates : (q + 1) * C.correctedUnaryGates < B)
    (hwhole :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
        9 * ((q + 1) * C.correctedUnaryGates) + 8 < B) :
    let Q := correctedParallelLabelCircuit C hM q
    let W := (12 + (N * M) * 2) +
      (N * M) * (q * 2)
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.count" =
          (q + 1) * C.correctedUnaryGates ∧
        σ.vars "block.baseWires" = W ∧
        (σ.arrs "block.previousWire").length =
          (q + 1) * C.correctedUnaryGates)
      producePreviousWireTable
      (fun σ τ =>
        GenericBoolGateArrays Q τ ∧
        τ.arrs "block.previousWire" =
          genericPreviousWireWords Q W ∧
        τ.vars "raw.gate.i" =
          (q + 1) * C.correctedUnaryGates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((9 + 6 +
          (4 * resultSlotDecision.height + 2) + 7 + 8)
        * ((q + 1) * C.correctedUnaryGates) + 6) := by
  dsimp
  exact produceGenericPreviousWireTable_spec
    (correctedParallelLabelCircuit C hM q)
    ((12 + (N * M) * 2) +
      (N * M) * (q * 2))
    hB hinputs hgates hwhole

/-- The exact previous-wire array produced above is the typed map
required by the generic nine-gate descriptor producer. -/
theorem correctedParallel_previousWireWords_eq
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) :
    genericPreviousWireWords
      (correctedParallelLabelCircuit C hM q)
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) =
      List.ofFn (fun i : Fin
        ((q + 1) * C.correctedUnaryGates) =>
        (boolBlockGateWire
          (baseWires :=
            ((12 + (N * M) * 2) +
              (N * M) * (q * 2)))
          (correctedParallelLabelCircuit C hM q)
          i).val) := by
  exact genericPreviousWireWords_eq_typed
    (correctedParallelLabelCircuit C hM q)
    ((12 + (N * M) * 2) +
      (N * M) * (q * 2))

/-- After its represented gate array and wire maps have been produced,
the shared fixed outer loop fills all six descriptor columns of the
actual corrected paper label stage. -/
theorem correctedParallel_boolBlockTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hB : 9 < B)
    (hinputs : (q + 1) * (N * M) < B)
    (hgates : (q + 1) * C.correctedUnaryGates < B)
    (hwires :
      ((12 + (N * M) * 2) +
        (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9 < B)
    (houtputGates :
      ((11 + (N * M) * 2) +
        (N * M) * q) +
        ((q + 1) * C.correctedUnaryGates) * 9 < B) :
    let Q := correctedParallelLabelCircuit C hM q
    let base := freePurifyCircuit N M q
    let input := correctedParallelInputWire N M q
    let zero := purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M))
    let one := purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M))
    let D := boolBlockRawCircuit base Q input zero one
    Spec B
      (fun σ =>
        GenericBoolGateArrays Q σ ∧
        σ.vars "raw.gate.count" =
          (q + 1) * C.correctedUnaryGates ∧
        σ.vars "source.gate.i" =
          (11 + (N * M) * 2) + (N * M) * q ∧
        DescriptorPrefixes D
          ((11 + (N * M) * 2) + (N * M) * q) σ ∧
        σ.vars "block.baseWires" =
          ((12 + (N * M) * 2) +
            (N * M) * (q * 2)) ∧
        σ.vars "block.zero" =
          (boolBlockWireCode
            (((12 + (N * M) * 2) +
              (N * M) * (q * 2)))
            ((q + 1) * C.correctedUnaryGates) (.inl zero)).val ∧
        σ.vars "block.one" =
          (boolBlockWireCode
            (((12 + (N * M) * 2) +
              (N * M) * (q * 2)))
            ((q + 1) * C.correctedUnaryGates) (.inl one)).val ∧
        σ.arrs "block.inputWire" =
          List.ofFn (fun a : Fin ((q + 1) * (N * M)) =>
            (boolBlockWireCode
            (((12 + (N * M) * 2) +
              (N * M) * (q * 2)))
            ((q + 1) * C.correctedUnaryGates)
              (.inl (input a))).val) ∧
        σ.arrs "block.previousWire" =
          List.ofFn (fun a : Fin
            ((q + 1) * C.correctedUnaryGates) =>
            (boolBlockGateWire
              (baseWires :=
                ((12 + (N * M) * 2) +
                  (N * M) * (q * 2))) Q a).val) ∧
        σ.vars "block.slot.count" = 9)
      emitAllBoolBlockDescriptors
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.vars "source.gate.i" =
          ((11 + (N * M) * 2) +
            (N * M) * q) +
            ((q + 1) * C.correctedUnaryGates) * 9 ∧
        τ.vars "raw.gate.i" =
          (q + 1) * C.correctedUnaryGates ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((((boolBlockGateBudget + 12) * 9 + 6)
          + 8) * ((q + 1) *
            C.correctedUnaryGates) + 6) := by
  dsimp
  exact emitAllGenericBoolBlockDescriptors_spec
    (correctedParallelLabelCircuit C hM q)
    (freePurifyCircuit N M q)
    (correctedParallelInputWire N M q)
    (purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M)))
    (purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M)))
    hB hinputs hgates hwires houtputGates

/-- A physical copy-major pass turns the corrected unary gate bank
into the exact parallel Boolean gate arrays used by the paper. -/
theorem correctedParallel_gateTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (hB : 9 < B)
    (hK : q + 1 < B)
    (hinputs : N * M < B)
    (hgates : C.correctedUnaryGates < B)
    (hKinputs : (q + 1) * (N * M) < B)
    (hKgates :
      (q + 1) * C.correctedUnaryGates < B)
    (hshift : ∀ copy : Fin (q + 1),
      ∀ i : Fin C.correctedUnaryGates,
      (N * M) * copy.val < B ∧
      C.correctedUnaryGates * copy.val < B ∧
      boolFirstOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        (N * M) * copy.val < B ∧
      boolFirstOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        C.correctedUnaryGates * copy.val < B ∧
      boolSecondOperand
          ((C.unaryCorrectedLabelCircuit hM).gate i) +
        C.correctedUnaryGates * copy.val < B) :
    let Q := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays
          Q σ ∧
        σ.vars "parallel.copy.count" = q + 1 ∧
        σ.vars "label.input.count" = N * M ∧
        σ.vars "label.gate.count" =
          C.correctedUnaryGates ∧
        (σ.arrs "raw.kind").length =
          (q + 1) * C.correctedUnaryGates ∧
        (σ.arrs "raw.arg0").length =
          (q + 1) * C.correctedUnaryGates ∧
        (σ.arrs "raw.arg1").length =
          (q + 1) * C.correctedUnaryGates)
      StrongSpernerParallelGateTableRAM.copyParallelGateTable
      (fun σ τ =>
        GenericBoolGateArrays
          (correctedParallelLabelCircuit C hM q) τ ∧
        StrongSpernerLabelBoolGateLoadRAM.LabelBoolGateArrays
          Q τ ∧
        τ.vars "parallel.copy" = q + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (((58 * C.correctedUnaryGates + 10) + 4)
        * (q + 1) + 6) := by
  dsimp
  exact StrongSpernerParallelGateTableRAM.copyParallelGateTable_spec
    (C.unaryCorrectedLabelCircuit hM)
    hB hK hinputs hgates hKinputs hKgates hshift

/-- The generic output-word theorem emits exactly the manuscript's
corrected parallel label-stage word at this instantiation. -/
theorem correctedParallel_labelWord_output
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    (σ τ : Lax808846Proofs.Imp.Env)
    (hout :
      τ.out = σ.out ++ bitWords
        (pureCircuitBits
          (boolBlockRawCircuit
            (freePurifyCircuit N M q)
            (correctedParallelLabelCircuit C hM q)
            (correctedParallelInputWire N M q)
            (purifyChainWireCode
              (12 + (N * M) * 2) N M q
              (.inl (freeRootZero N M)))
            (purifyChainWireCode
              (12 + (N * M) * 2) N M q
              (.inl (freeRootOne N M)))))) :
    τ.out = σ.out ++
      bitWords (pureCircuitBits
        (freePurifyStrongSpernerCircuit C hM q)) := by
  simpa only [correctedParallel_block_circuit_eq]
    using hout

/-- The output of the fixed two-loop input-map initializer is exactly
the old-wire input map required by the corrected Boolean-block
producer. -/
theorem correctedParallel_inputWireWords_eq
    (N M q blockGates : ℕ) :
    StrongSpernerPurifyInputCellRAM.purifyInputWireWords
      N M q =
      List.ofFn (fun a : Fin ((q + 1) * (N * M)) =>
        (boolBlockWireCode
          ((12 + (N * M) * 2) +
            (N * M) * (q * 2))
          blockGates
          (.inl (correctedParallelInputWire
            N M q a))).val) := by
  apply List.ext_getElem
  · simp [StrongSpernerPurifyInputCellRAM.purifyInputWireWords]
  · intro i hi hj
    simp [StrongSpernerPurifyInputCellRAM.purifyInputWireWords,
      correctedParallelInputWire,
      boolBlockWireCode,
      finSumFinEquiv_apply_left,
      Fin.val_castAdd]

end StrongSpernerCorrectedParallelBlockRAM
end FairDivision.FE.Hardness
