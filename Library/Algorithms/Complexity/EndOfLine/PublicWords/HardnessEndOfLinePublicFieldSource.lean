import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformFieldSource
import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceFP
import Algorithms.Complexity.EndOfLine.Mesh.HardnessEndOfLinePolynomialMesh

/-!
# Actual canonical GameTheory EOL to public StrongSperner source

The existing upstream promise flag chooses the exact constructed field
circuit on valid EOL instances. Invalid promises use one fixed scoped grid
circuit; the canonical upstream EOL relation then accepts the empty answer.
The source is an actual total FP word function, and its canonical target
syntax is proved on every original Boolean input.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PublicFieldSource

open FairDivision.Optimization Complexity Std.Sat
open FairDivision.FE FairDivision.FE.Hardness
open GameTheory.Complexity.Backend
open StrongSpernerUnaryInputCodec

abbrev Word := List Bool

/-- The existing source promise is decided by its native Boolean-list equalities. -/
local instance sourceValidDecidable (input : Word) : Decidable (endOfLineSourceValid input) := by
  unfold endOfLineSourceValid
  infer_instance

def bits (input : Word) : ℕ := PublicSourceTable.bits input

noncomputable def validCircuit (input : Word) :
    StrongSpernerCircuit (3 * bits input + 1) (PolynomialMesh.sideLength (bits input))
      (FieldProgram.fieldCircuitGateCount (PublicSourceScoped.circuits input) (PublicSourceFP.sourceZero input)
        (PolynomialMesh.sideLength (bits input))) :=
  FieldProgram.fieldCircuit (PublicSourceScoped.circuits input) (PublicSourceFP.sourceZero input)
    (PolynomialMesh.sideLength (bits input))

/-- One fixed, scoped, positive-dimensional target for invalid source words. -/
def fallbackCircuit : StrongSpernerCircuit 1 2 1 where
  circuit := { gate := fun _ => .constant false, output := fun _ => ⟨0, by omega⟩ }
  circuitScoped := by intro i; trivial

def fallbackBits : Word := strongSpernerCircuitBits fallbackCircuit

/-- Complete actual source function on the public canonical EOL codec. -/
def sourceBits (input : Word) : Word :=
  if endOfLineSourceValid input then
    FieldProgram.UniformFieldSource.sourceBits (PublicSourceFP.sourceBits input)
  else fallbackBits

/-- Actual machine-based FP; source promise checking is reused upstream. -/
theorem source_mem_FP : sourceBits ∈ FP := by
  have hValid : (FieldProgram.UniformFieldSource.sourceBits ∘ PublicSourceFP.sourceBits) ∈ FP :=
    mem_FP_comp (f := PublicSourceFP.sourceBits) (g := FieldProgram.UniformFieldSource.sourceBits)
      PublicSourceFP.source_mem_FP FieldProgram.UniformFieldSource.source_mem_FP
  unfold sourceBits
  exact PublicSourceFP.sourceValid_pred.ite_mem_FP hValid (constFn_mem_FP fallbackBits)

/-- Exact target word on every source-valid canonical EOL instance. -/
theorem source_on_valid (input : Word) (hSource : endOfLineSourceValid input) :
    sourceBits input = strongSpernerCircuitBits (validCircuit input) := by
  rw [sourceBits, if_pos hSource, PublicSourceFP.source_on_word,
    FieldProgram.UniformFieldSource.source_on_internal]
  rfl

/-- Exact total fallback on every invalid source promise. -/
theorem source_on_invalid (input : Word) (hSource : ¬ endOfLineSourceValid input) :
    sourceBits input = strongSpernerCircuitBits fallbackCircuit := by
  simp [sourceBits, hSource, fallbackBits]

/-- Every actual source output is one canonical positive-dimensional,
unary-side-length, well-scoped StrongSperner circuit word. -/
theorem canonical_source (input : Word) :
    ∃ (N M gates : ℕ) (C : StrongSpernerCircuit N M gates),
      0 < N ∧ 2 ≤ M ∧ sourceBits input = strongSpernerCircuitBits C := by
  by_cases hSource : endOfLineSourceValid input
  · exact ⟨_, _, _, validCircuit input, by omega, PolynomialMesh.sideLength_two_le _, source_on_valid input hSource⟩
  · exact ⟨1, 2, 1, fallbackCircuit, by omega, by omega, source_on_invalid input hSource⟩

/-- The exact actual constructed target decodes every accepted answer to
an exclusive retained endpoint, before the actual FP decoder serializes it. -/
theorem valid_every_answer_endpoint (input : Word) (hSource : endOfLineSourceValid input)
    (answer : Word)
    (hAnswer : ((validCircuit input).promisedLabel (PolynomialMesh.sideLength_two_le _)).IsTwoSignAnswerWord answer) :
    ∃ v, FieldProgram.decodeCircuitAnswer (bits input) (PolynomialMesh.sideLength (bits input)) answer = some v ∧
      v ≠ PublicSourceFP.sourceZero input ∧
      RoutedEndpoints.IsEndpoint (PublicSourceScoped.circuits input).predecessorFun
        (PublicSourceScoped.circuits input).successorFun v := by
  let E := (PublicSourceFP.promisedInstance input hSource).toFiniteEOLInstance
  obtain ⟨v, hv, hEndpoint⟩ := PolynomialMesh.every_circuit_answer_endpoint
    (PublicSourceScoped.circuits input) E rfl rfl answer hAnswer
  exact ⟨v, hv, hEndpoint.1, hEndpoint.2⟩

/-- This is the literal canonical EOL relation, with no raw-mismatch
weakening of its exclusive degree-one endpoint requirement. -/
theorem valid_every_answer_relation (input : Word) (hSource : endOfLineSourceValid input)
    (answer : Word)
    (hAnswer : ((validCircuit input).promisedLabel (PolynomialMesh.sideLength_two_le _)).IsTwoSignAnswerWord answer) :
    ∃ v, FieldProgram.decodeCircuitAnswer (bits input) (PolynomialMesh.sideLength (bits input)) answer = some v ∧
      endOfLineRelation input (eolWordToList v) := by
  obtain ⟨v, hv, hNe, hEndpoint⟩ := valid_every_answer_endpoint input hSource answer hAnswer
  exact ⟨v, hv, PublicSourceFP.endpoint_relation input hSource v hNe hEndpoint⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PublicFieldSource
