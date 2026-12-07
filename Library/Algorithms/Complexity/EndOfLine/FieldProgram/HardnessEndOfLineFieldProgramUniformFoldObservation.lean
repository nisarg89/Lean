import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramRecordedCollection

/-!
# Exact typed agreement of the actual arithmetic-fold source writer

The final actual Program recording is constructed by the ordinary shared
binary builder. Its exact postorder shape is then compared with each literal
field of the FP fold emitter. This closes uniformity without assuming that an
arbitrary fold evaluator is polynomial-time.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable UniformRationalPostorder
open UniformRationalExpressionBuilders
open Complexity
open FairDivision.FE

variable {N gs gp inputs : ℕ}
variable (C : EOLCircuitPair N gs gp)

namespace Recorded

private theorem fold_record_getD (op : Binary) (q : ℚ) (xs : List (Recorded C inputs))
    (row : ℕ) (hRow : row < (fold C op q xs).cells C) :
    (fold C op q xs).recording.code ⟨row, hRow⟩ =
      ((fold C op q xs).code C).getD row (Record.literal 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [code_length] using hRow)]
  simp only [code, List.getElem_ofFn]

theorem fold_record_old (op : Binary) (q : ℚ) (xs : List (Recorded C inputs))
    (row : ℕ) (hRow : row < inputCells C xs) :
    (fold C op q xs).recording.code ⟨row, by change row < cells C (fold C op q xs); rw [cells_fold]; omega⟩ =
      (prefixRecording C xs).code ⟨row, by simpa using hRow⟩ := by
  rw [fold_record_getD C op q xs row (by rw [cells_fold]; omega), code_fold]
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using hRow)]
  exact prefix_record_getD C xs row hRow

theorem fold_record_seed (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) :
    (fold C op q xs).recording.code ⟨inputCells C xs, by
      change inputCells C xs < cells C (fold C op q xs)
      rw [cells_fold]
      omega⟩ = Record.literal q := by
  rw [fold_record_getD C op q xs _ (by rw [cells_fold]; omega), code_fold]
  rw [List.getD_append _ _ _ _ (by simp),
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [inputCode_length, Nat.sub_self, List.getD_cons_zero]

theorem fold_record_step (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) (t : ℕ) (ht : t < xs.length) :
    (fold C op q xs).recording.code ⟨inputCells C xs + 1 + t, by
      change inputCells C xs + 1 + t < cells C (fold C op q xs)
      rw [cells_fold]
      omega⟩ =
      Record.binary op.opcode
        ((«prefix» C xs).program.output ⟨xs.length - 1 - t, by omega⟩).val (inputCells C xs + t) := by
  rw [fold_record_getD C op q xs _ (by rw [cells_fold]; omega), code_fold]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, inputCode_length, List.length_singleton]
  rw [show inputCells C xs + 1 + t - (inputCells C xs + 1) = t by omega]
  rw [tailCode_getD _ _ _ _ (by simpa using ht), inputRefs_length, prefix_output_getD C xs _ (by omega)]

end Recorded

private theorem binaryScalar_field (opcode a b A i : ℕ) (hi : i < 11 + A) :
    binaryScalar opcode a b i = (Record.binary opcode a b).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [binaryScalar, Record.binary, Record.field, Record.scalar]
  · simp [binaryScalar, Record.binary, Record.field, h, hi,
      show i ≠ 0 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega]

/-- The actual collector's data sidecar is precisely its constructive
collection of the supplied child sidecars. -/
theorem collect_recording {k : ℕ} (family : Fin k → Fragment inputs 1)
    (f : Word → Word) (n A count : Word → ℕ) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (hc : count z = k)
    (hChildren : ∀ i : Fin k, Describes C (family i) (child f z i.val)) :
    (Describes.collect C k family f n A count z hn hA hc hChildren).recording =
      Recording.collect C k family (fun i => (hChildren i).recording) := by
  induction k generalizing count with
  | zero => rfl
  | succ k ih =>
      change (Recording.parallel C
        (Describes.collect C k (fun j => family j.castSucc) f n A (fun _ => k) z hn hA rfl
          (fun j => hChildren j.castSucc)).recording (hChildren (Fin.last k)).recording).outputs C _ = _
      rw [ih]
      rfl

/-- Complete typed arithmetic-fold agreement. All premises merely state the
already established canonical meanings of the actual child source routines. -/
def fold_describes (n A count : Word → ℕ) (op : Binary) (q : ℚ) (args : Word → Word)
    (z : Word) (hn : n z = inputs) (hA : A z = N) (k : ℕ) (hc : count z = k)
    (actualArgs : Fin k → Expression inputs)
    (hArgs : ∀ i : Fin k, Describes C (actualArgs i).compile (child args z i.val)) :
    Describes C (Expression.compile ((List.ofFn actualArgs).foldr op.expression (.literal q)))
      (UniformRationalExpressionBuilders.fold n A count op.opcode q args z) := by
  let packed (i : Fin k) : Recorded C inputs := ⟨actualArgs i, (hArgs i).recording⟩
  let xs := List.ofFn packed
  let p := UniformRationalPostorder.collect args n A count
  let collected := Fragment.collect k (fun i => (actualArgs i).compile)
  let hp : Describes C collected (p z) :=
    Describes.collect C k (fun i => (actualArgs i).compile) args n A count z hn hA hc hArgs
  have hLength : xs.length = k := List.length_ofFn
  have hPrefixCells : collected.cells = Recorded.inputCells C xs :=
    Recorded.collect_cells_ofFn C packed
  have hpCells : cells (p z) = Recorded.inputCells C xs := hp.cells_eq.trans hPrefixCells
  have hpCode : List.ofFn hp.recording.code = Recorded.inputCode C xs := by
    change List.ofFn (Describes.collect C k (fun i => (actualArgs i).compile) args n A count z hn hA hc hArgs).recording.code = _
    rw [collect_recording]
    exact Recorded.collect_record_list C k packed
  have hpOutputList : List.ofFn (fun j => (collected.program.output j).val) = Recorded.inputRefs C xs :=
    Recorded.collect_output_list C k packed
  have hpOutput (i : Fin k) : outputRef (p z) i.val = (Recorded.inputRefs C xs).getD i.val 0 := by
    rw [← hpOutputList, List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]
    exact hp.output_eq i
  have hExpr : (Recorded.fold C op q xs).expression = (List.ofFn actualArgs).foldr op.expression (.literal q) := by
    rw [Recorded.expression_fold]
    change (List.map Recorded.expression (List.ofFn packed)).foldr op.expression (.literal q) = _
    rw [List.map_ofFn]
    rfl
  have h : Describes C (Recorded.fold C op q xs).expression.compile (foldTail p count op.opcode q z) := by
    refine {
      recording := (Recorded.fold C op q xs).recording
      inputs_eq := (foldTail_inputs p count op.opcode q z).trans hp.inputs_eq
      arity_eq := (foldTail_maxArity p count op.opcode q z).trans hp.arity_eq
      cells_eq := ?_
      outputs_eq := foldTail_outputs p count op.opcode q z
      output_eq := ?_
      code_eq := ?_ }
    · rw [foldTail_cells, hpCells, hc]
      change Recorded.inputCells C xs + 1 + k = Recorded.cells C (Recorded.fold C op q xs)
      rw [Recorded.cells_fold, hLength]
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change outputRef (foldTail p count op.opcode q z) 0 = _
      rw [foldTail_outputRef, hpCells, hc]
      change Recorded.inputCells C xs + k = Recorded.output C (Recorded.fold C op q xs)
      rw [Recorded.output_fold, hLength]
    · intro row fld hFld
      let S := Recorded.inputCells C xs
      have hWidth : fld < rowWidth (p z) := by simpa only [hp.rowWidth C] using hFld
      by_cases hOld : row.val < S
      · rw [foldTail_recordField_old p count op.opcode q z row.val fld (by simpa only [hpCells] using hOld) hWidth]
        have hr : row.val < collected.cells := by rwa [hPrefixCells]
        rw [hp.code_eq ⟨row.val, hr⟩ fld hFld]
        have hRecord : hp.recording.code ⟨row.val, hr⟩ =
            (Recorded.inputCode C xs).getD row.val (Record.literal 0) := by
          rw [← hpCode, List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn]
        rw [hRecord, Recorded.fold_record_old C op q xs row.val hOld,
          Recorded.prefix_record_getD C xs row.val hOld]
      · by_cases hSeed : row.val = S
        · have hRow : row = ⟨S, by
                change S < Recorded.cells C (Recorded.fold C op q xs)
                rw [Recorded.cells_fold]
                dsimp [S]
                omega⟩ := Fin.ext hSeed
          rw [hRow, Recorded.fold_record_seed C op q xs]
          have hLiteral := foldTail_recordField_seed p count op.opcode q z fld hWidth
          simpa only [hpCells, hp.arity_eq] using hLiteral
        · let t := row.val - S - 1
          have ht : t < xs.length := by
            have hBound := row.isLt
            change row.val < Recorded.cells C (Recorded.fold C op q xs) at hBound
            rw [Recorded.cells_fold] at hBound
            dsimp [S, t] at *
            omega
          have hIndex : row.val = S + 1 + t := by dsimp [t]; omega
          have hStep := foldTail_recordField_step p count op.opcode q z t fld (by rwa [hc, ← hLength]) hWidth
          rw [hc] at hStep
          have hBack : k - 1 - t < k := by omega
          have hRef : outputRef (p z) (k - 1 - t) =
              ((Recorded.«prefix» C xs).program.output ⟨xs.length - 1 - t, by omega⟩).val := by
            rw [hpOutput ⟨k - 1 - t, hBack⟩]
            simpa only [hLength] using Recorded.prefix_output_getD C xs (xs.length - 1 - t) (by omega)
          rw [hRef, binaryScalar_field _ _ _ N fld hFld, hpCells] at hStep
          have hRow : row = ⟨S + 1 + t, by
                change S + 1 + t < Recorded.cells C (Recorded.fold C op q xs)
                rw [Recorded.cells_fold]
                dsimp [S]
                omega⟩ := Fin.ext hIndex
          rw [hRow, Recorded.fold_record_step C op q xs t ht]
          exact hStep
  rw [hExpr] at h
  exact h

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
