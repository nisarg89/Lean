import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawSourceRAM
import Mathlib.Tactic

/-!
# Constructive interpretation of physical raw Boolean-gate columns

The four source columns are sufficient to reconstruct the typed
StrongSperner Boolean circuit. The seven-way gate decoder below is
total and uses only bounded numeric comparisons, so subsequent paper
gadget passes can read the columns without an oracle for the source
circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateDecode

open StrongSpernerRawGateArraysRAM
open StrongSpernerRawOutputRAM
open StrongSpernerRawDescriptorFinish

/-- Decode a raw three-cell gate record. Invalid tags and addresses
return `none`; the physical public parser guarantees valid records
on canonical source words. -/
def decodeRawBoolGate (inputs gates : ℕ)
    (kind arg0 arg1 : ℕ) :
    Option (FairDivision.FE.BoolGate inputs gates) :=
  match kind with
  | 0 =>
      if h : arg0 < inputs then
        some (.input ⟨arg0, h⟩)
      else none
  | 1 => some (.constant false)
  | 2 => some (.constant true)
  | 3 =>
      if h : arg0 < gates then
        some (.negate ⟨arg0, h⟩)
      else none
  | 4 =>
      if h0 : arg0 < gates then
        if h1 : arg1 < gates then
          some (.conj ⟨arg0, h0⟩ ⟨arg1, h1⟩)
        else none
      else none
  | 5 =>
      if h0 : arg0 < gates then
        if h1 : arg1 < gates then
          some (.disj ⟨arg0, h0⟩ ⟨arg1, h1⟩)
        else none
      else none
  | 6 =>
      if h0 : arg0 < gates then
        if h1 : arg1 < gates then
          some (.exclusiveOr ⟨arg0, h0⟩ ⟨arg1, h1⟩)
        else none
      else none
  | _ => none

theorem decodeRawBoolGate_exact
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) :
    decodeRawBoolGate inputs gates
      (boolKind g) (boolFirstOperand g)
      (boolSecondOperand g) = some g := by
  cases g with
  | input i =>
      simp [decodeRawBoolGate, boolKind,
        boolFirstOperand, boolSecondOperand, i.isLt]
  | constant b =>
      cases b <;>
        simp [decodeRawBoolGate, boolKind,
          boolFirstOperand, boolSecondOperand]
  | negate i =>
      simp [decodeRawBoolGate, boolKind,
        boolFirstOperand, boolSecondOperand, i.isLt]
  | conj i j =>
      simp [decodeRawBoolGate, boolKind,
        boolFirstOperand, boolSecondOperand,
        i.isLt, j.isLt]
  | disj i j =>
      simp [decodeRawBoolGate, boolKind,
        boolFirstOperand, boolSecondOperand,
        i.isLt, j.isLt]
  | exclusiveOr i j =>
      simp [decodeRawBoolGate, boolKind,
        boolFirstOperand, boolSecondOperand,
        i.isLt, j.isLt]

/-- A row read from the four physical arrays returns the exact
typed Boolean gate of the source circuit. -/
theorem decodeRawBoolGate_at
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Lax808846Proofs.Imp.Env)
    (h : RawSourceDescriptorArrays C σ)
    (i : Fin gates) :
    decodeRawBoolGate (N * Nat.size M) gates
      ((σ.arrs "raw.kind")[i.val]'(by rw [h.1]; simpa [kindWords] using i.isLt))
      ((σ.arrs "raw.arg0")[i.val]'(by rw [h.2.1]; simpa [firstOperandWords] using i.isLt))
      ((σ.arrs "raw.arg1")[i.val]'(by rw [h.2.2.1]; simpa [secondOperandWords] using i.isLt)) =
        some (C.circuit.gate i) := by
  simpa only [h.1,h.2.1,h.2.2.1,kindWords,firstOperandWords,secondOperandWords,List.getElem_ofFn] using
    decodeRawBoolGate_exact (C.circuit.gate i)

theorem rawOutputAddress_at
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (σ : Lax808846Proofs.Imp.Env)
    (h : RawSourceDescriptorArrays C σ)
    (i : Fin N) :
    (σ.arrs "raw.output")[i.val]'(by rw [h.2.2.2]; simpa [outputAddressWords] using i.isLt) =
      (C.circuit.output i).val := by
  simp only [h.2.2.2,outputAddressWords,List.getElem_ofFn]

end StrongSpernerRawGateDecode
end FairDivision.FE.Hardness
