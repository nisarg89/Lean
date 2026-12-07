import ArithmeticPrograms.Rational.UniformRationalProgramRepresentation
import ArithmeticPrograms.Rational.UniformRationalPostorderLaws

/-!
# Exact code/output observations of uniform postorder tables

An observation identifies every header, every actual output address and every
field of every real Program instruction. Its recording sidecar additionally
identifies actual pointer circuits and output restrictions. Extra malformed
padding is irrelevant to this exact instruction/output agreement relation.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalProgramTable

open RationalCircuitProgram
open UniformRationalPostorder
open FairDivision.FE

variable {N gs gp inputs outputs : ℕ}

structure Describes (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs) (word : List Bool) where
  recording : Recording C p
  inputs_eq : UniformRationalProgramTable.inputs word = inputs
  arity_eq : maxArity word = N
  cells_eq : cells word = p.cells
  outputs_eq : UniformRationalProgramTable.outputs word = outputs
  output_eq : ∀ j : Fin outputs, outputRef word j.val = (p.program.output j).val
  code_eq : ∀ (i : Fin p.cells) (field : ℕ), field < 11 + N →
    recordField word i.val field = (recording.code i).field N field

namespace Describes

variable (C : EOLCircuitPair N gs gp)

/-- Exact actual instructions can be recovered directly from the record
sidecar of any described uniform output. -/
theorem instruction {p : Fragment inputs outputs} {word : List Bool}
    (h : Describes C p word) (i : Fin p.cells) :
    InstructionMatches C (h.recording.code i) (p.program.code i) := h.recording.matches i

theorem rowWidth {p : Fragment inputs outputs} {word : List Bool}
    (h : Describes C p word) : rowWidth word = 11 + N := by simp [UniformRationalProgramTable.rowWidth, h.arity_eq]

/-- A literal empty table agrees with the actual empty shared Program. -/
def empty (n A : List Bool → ℕ) (z : List Bool) (hn : n z = inputs) (hA : A z = N) :
    Describes C (Fragment.empty inputs) (UniformRationalPostorder.empty n A z) where
  recording := Recording.empty C
  inputs_eq := by
    rw [UniformRationalPostorder.empty_eq]
    exact (inputs_encode _ _ _ _ _ (by intro v hv; simp [values] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)).trans hn
  arity_eq := by
    rw [UniformRationalPostorder.empty_eq]
    exact (maxArity_encode _ _ _ _ _ (by intro v hv; simp [values] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)).trans hA
  cells_eq := by
    rw [UniformRationalPostorder.empty_eq]
    exact cells_encode _ _ _ _ _ (by intro v hv; simp [values] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)
  outputs_eq := by
    rw [UniformRationalPostorder.empty_eq]
    exact outputs_encode _ _ _ _ _ (by intro v hv; simp [values] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega)
  output_eq := fun j => Fin.elim0 j
  code_eq := fun i => Fin.elim0 i

/-- Appending an explicit record gives the actual shared final instruction.
The scalar rule hypothesis identifies a finite row, not an evaluator. -/
def emit {out : ℕ} {p : Fragment inputs out} {«prefix» : List Bool → List Bool}
    {rule : List Bool → ℕ} (z : List Bool) (h : Describes C p («prefix» z))
    (op : Op inputs p.cells) (record : Record) (hOp : InstructionMatches C record op)
    (hRule : ∀ i < 11 + N, rule (Complexity.pair z (List.replicate i true)) = record.field N i) :
    Describes C (p.emit op) (UniformRationalPostorder.append «prefix» rule z) where
  recording := h.recording.emit C op record hOp
  inputs_eq := by simpa using (append_inputs «prefix» rule z).trans h.inputs_eq
  arity_eq := by simpa using (append_maxArity «prefix» rule z).trans h.arity_eq
  cells_eq := by simpa [h.cells_eq] using append_cells «prefix» rule z
  outputs_eq := append_outputs «prefix» rule z
  output_eq := by
    intro j
    fin_cases j
    simpa [Fragment.emit, Fragment.outputs, Fragment.append, h.cells_eq] using append_outputRef «prefix» rule z
  code_eq := by
    intro i fld hFld
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change recordField (append «prefix» rule z) p.cells fld =
        (Fin.lastCases (motive := fun _ => Record) (record.relocate 0) (fun j => (h.recording.code j).relocate 0) (Fin.last p.cells)).field N fld
      simp only [Fin.lastCases_last,Record.relocate_zero]
      exact (congrArg (fun t => recordField (append «prefix» rule z) t fld) h.cells_eq.symm).trans
        ((append_recordField_last «prefix» rule z fld (by simpa [h.rowWidth C] using hFld)).trans
          (hRule fld hFld))
    · change recordField (append «prefix» rule z) j.val fld =
        (Fin.lastCases (motive := fun _ => Record) (record.relocate 0) (fun q => (h.recording.code q).relocate 0) j.castSucc).field N fld
      rw [append_recordField_old «prefix» rule z j.val fld (by simpa [h.cells_eq] using j.isLt)
        (by simpa [h.rowWidth C] using hFld), h.code_eq j fld hFld]
      simp

end Describes

end FairDivision.Optimization.UniformRationalProgramTable
