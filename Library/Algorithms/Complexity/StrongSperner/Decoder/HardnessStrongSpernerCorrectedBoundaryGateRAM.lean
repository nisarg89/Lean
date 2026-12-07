import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryFieldsRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerLabelBoolGateStoreRAM
import Mathlib.Tactic

/-!
# One physical boundary-correction gate in the final label bank

The four-case fixed selector fills the source registers and the common
three-column store inserts exactly the corresponding corrected unary
circuit gate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedBoundaryGateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerCorrectedBoundaryFieldsRAM
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerGenericBoolGateMemory

def emitCorrectedBoundaryGate : Com :=
  .seq chooseCorrectedBoundaryFields
    storeLabelGateTriple

theorem emitCorrectedBoundaryGate_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (coordinate : Fin N) (slot : Fin 4)
    (hB : 9 < B)
    (hUnaryInputs : N * M < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hExact0 : exactReference N M 0
      coordinate.val < B)
    (hExact1 : exactReference N M 1
      coordinate.val < B)
    (hExactM : exactReference N M M
      coordinate.val < B)
    (hRawOutput :
      (C.unaryRawRef hM coordinate).val < B)
    (hBase0 : boundaryReference
      N M gates coordinate.val 0 < B)
    (hBase1 : boundaryReference
      N M gates coordinate.val 1 < B)
    (hBase2 : boundaryReference
      N M gates coordinate.val 2 < B) :
    let P := C.unaryCorrectedLabelCircuit hM
    let address := unaryCorrectedBlockGate
      (rawGates := C.unaryRawGates)
      coordinate slot
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = address.val ∧
        σ.vars "unary.boundary.slot" =
          slot.val ∧
        σ.vars "unary.boundary.exact0" =
          exactReference N M 0 coordinate.val ∧
        σ.vars "unary.boundary.exact1" =
          exactReference N M 1 coordinate.val ∧
        σ.vars "unary.boundary.exactM" =
          exactReference N M M coordinate.val ∧
        σ.vars "unary.boundary.rawOutput" =
          (C.unaryRawRef hM coordinate).val ∧
        σ.vars "unary.boundary.base0" =
          boundaryReference N M gates
            coordinate.val 0 ∧
        σ.vars "unary.boundary.base1" =
          boundaryReference N M gates
            coordinate.val 1 ∧
        σ.vars "unary.boundary.base2" =
          boundaryReference N M gates
            coordinate.val 2 ∧
        LabelBoolGatePrefixes P
          address.val σ)
      emitCorrectedBoundaryGate
      (fun σ τ =>
        LabelBoolGatePrefixes P
          (address.val + 1) τ ∧
        τ.vars "raw.gate.i" =
          address.val ∧
        τ.vars "unary.boundary.slot" =
          slot.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      39 := by
  dsimp
  intro σ ⟨hCursorσ, hSlotσ,
    hExact0σ, hExact1σ,
    hExactMσ, hRawσ,
    hBase0σ, hBase1σ,
    hBase2σ, hPrefixσ⟩
  let P := C.unaryCorrectedLabelCircuit hM
  let address := unaryCorrectedBlockGate
    (rawGates := C.unaryRawGates)
    coordinate slot
  obtain ⟨υ, rFields, hTripleυ,
    hArrυ, hinυ, houtυ⟩ :=
    (chooseCorrectedBoundaryFields_spec
      N M gates coordinate.val
      (C.unaryRawRef hM coordinate).val
      slot.val B (by omega)
      (slot.isLt.trans (by omega))
      hExact0 hExact1 hExactM
      hRawOutput hBase0 hBase1
      hBase2)
      σ ⟨hSlotσ, hExact0σ,
        hExact1σ, hExactMσ,
        hRawσ, hBase0σ,
        hBase1σ, hBase2σ⟩
  have hCursorυ : υ.vars "raw.gate.i" =
      address.val := by
    rw [rFields.frame_var "raw.gate.i"
      (by decide)]
    exact hCursorσ
  have hSlotυ :
      υ.vars "unary.boundary.slot" =
        slot.val := by
    rw [rFields.frame_var
      "unary.boundary.slot" (by decide)]
    exact hSlotσ
  have hPrefixυ : LabelBoolGatePrefixes P
      address.val υ := by
    rcases hPrefixσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hArrυ]; exact hk
    · rw [hArrυ]; exact ha0
    · rw [hArrυ]; exact ha1
  have hSemantic :=
    correctedBoundaryGate_triple
      C hM coordinate slot
  have hRegisters : GenericBoolGateRegisters
      P address υ := by
    refine ⟨hCursorυ, ?_, ?_, ?_⟩
    · exact (congrArg (fun x => x.1)
        hTripleυ).trans
        (congrArg (fun x => x.1)
          hSemantic).symm
    · exact (congrArg (fun x => x.2.1)
        hTripleυ).trans
        (congrArg (fun x => x.2.1)
          hSemantic).symm
    · exact (congrArg (fun x => x.2.2)
        hTripleυ).trans
        (congrArg (fun x => x.2.2)
          hSemantic).symm
  obtain ⟨τ, rStore, hPrefixτ,
    _, hinτ, houtτ⟩ :=
    (storeLabelBoolGateTriple_spec
      P address (by omega) hUnaryInputs
      hCorrected)
      υ ⟨hRegisters, hPrefixυ⟩
  have hCursorτ : τ.vars "raw.gate.i" =
      address.val := by
    rw [rStore.frame_var "raw.gate.i"
      (by decide)]
    exact hCursorυ
  have hSlotτ :
      τ.vars "unary.boundary.slot" =
        slot.val := by
    rw [rStore.frame_var
      "unary.boundary.slot" (by decide)]
    exact hSlotυ
  exact ⟨τ,
    by simpa [emitCorrectedBoundaryGate]
      using rFields.seq rStore,
    hPrefixτ, hCursorτ, hSlotτ,
    by rw [hinτ, hinυ],
    by rw [houtτ, houtυ]⟩

end StrongSpernerCorrectedBoundaryGateRAM
end FairDivision.FE.Hardness
