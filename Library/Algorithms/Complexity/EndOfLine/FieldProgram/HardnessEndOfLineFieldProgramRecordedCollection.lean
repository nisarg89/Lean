import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramRecordedFold

/-!
# Exact collected child record and output lists

These are identities of the actual shared collector's instruction/output
arrays. The list append proof reuses its literal last-child construction.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable
open FairDivision.FE

variable {N gs gp inputs : ℕ}
variable (C : EOLCircuitPair N gs gp)

namespace Recorded

/-- The actual finite collector, with the children's existing exact sidecars. -/
def «prefix» (xs : List (Recorded C inputs)) : Fragment inputs xs.length :=
  Fragment.collect xs.length (fun i => xs[i.val].expression.compile)

def prefixRecording (xs : List (Recorded C inputs)) : Recording C («prefix» C xs) :=
  Recording.collect C xs.length (fun i => xs[i.val].expression.compile) (fun i => xs[i.val].recording)

theorem collect_cells_ofFn {n : ℕ} (f : Fin n → Recorded C inputs) :
    (Fragment.collect n (fun i => (f i).expression.compile)).cells = inputCells C (List.ofFn f) := by
  rw [Fragment.collect_cells, ← List.sum_ofFn]
  simp only [inputCells, List.map_ofFn]
  rfl

@[simp] theorem prefix_cells (xs : List (Recorded C inputs)) :
    («prefix» C xs).cells = inputCells C xs := by
  simpa only [«prefix», List.ofFn_getElem] using
    (collect_cells_ofFn C (fun i : Fin xs.length => xs[i.val]))

theorem inputCode_append (xs ys : List (Recorded C inputs)) :
    inputCode C (xs ++ ys) = inputCode C xs ++ (inputCode C ys).map (Record.relocate (inputCells C xs)) := by
  induction xs with
  | nil => simp [inputCode, inputCells, show Record.relocate 0 = id from funext Record.relocate_zero]
  | cons a xs ih =>
      simp [inputCode, inputCells, ih, List.map_append, List.map_map,
        Function.comp_def, Record.relocate_relocate, List.append_assoc, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]

theorem inputRefs_append (xs ys : List (Recorded C inputs)) :
    inputRefs C (xs ++ ys) = inputRefs C xs ++ (inputRefs C ys).map (· + inputCells C xs) := by
  induction xs with
  | nil => simp [inputRefs, inputCells]
  | cons a xs ih =>
      simp [inputRefs, inputCells, ih, List.map_append, List.map_map,
        Function.comp_def, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem collect_record_list (n : ℕ) (f : Fin n → Recorded C inputs) :
    List.ofFn (Recording.collect C n (fun i => (f i).expression.compile) (fun i => (f i).recording)).code =
      inputCode C (List.ofFn f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let tail := Recording.collect C n (fun i => (f i.castSucc).expression.compile)
        (fun i => (f i.castSucc).recording)
      let last := f (Fin.last n)
      change List.ofFn (tail.parallel C last.recording).code = _
      rw [code_parallel C, show List.ofFn tail.code = _ from ih (fun i => f i.castSucc)]
      rw [List.ofFn_succ_last, inputCode_append, collect_cells_ofFn C]
      simp [inputCode, last, code, List.map_ofFn]

/-- All collected instructions, including actual pointer argument shifts. -/
theorem prefix_record_list (xs : List (Recorded C inputs)) :
    List.ofFn (prefixRecording C xs).code = inputCode C xs := by
  have h := collect_record_list C xs.length (fun i => xs[i.val])
  rw [List.ofFn_getElem] at h
  exact h

theorem collect_output_list (n : ℕ) (f : Fin n → Recorded C inputs) :
    List.ofFn (fun j => ((Fragment.collect n (fun i => (f i).expression.compile)).program.output j).val) =
      inputRefs C (List.ofFn f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let tail := Fragment.collect n (fun i => (f i.castSucc).expression.compile)
      let last := f (Fin.last n)
      change List.ofFn (fun j : Fin (n + 1) =>
        ((tail.parallel last.expression.compile).program.output j).val) = _
      rw [List.ofFn_succ_last, List.ofFn_succ_last, inputRefs_append]
      have hFin : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
      have hCast (i : Fin n) : i.castSucc = i.castAdd 1 := rfl
      rw [hFin]
      simp only [Fragment.parallel, hCast, Fin.addCases_left, Fin.addCases_right,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [show (List.ofFn fun j => (tail.program.output j).val) = _ from ih (fun i => f i.castSucc),
        collect_cells_ofFn C]
      simp [inputRefs, output, last, Nat.add_comm]
      exact ⟨rfl, rfl⟩

/-- Every designated collected child output has its literal cumulative offset. -/
theorem prefix_output_list (xs : List (Recorded C inputs)) :
    List.ofFn (fun i => ((«prefix» C xs).program.output i).val) = inputRefs C xs := by
  simpa only [«prefix», List.ofFn_getElem] using
    collect_output_list C xs.length (fun i => xs[i.val])

theorem prefix_output_getD (xs : List (Recorded C inputs)) (i : ℕ) (hi : i < xs.length) :
    (inputRefs C xs).getD i 0 = ((«prefix» C xs).program.output ⟨i, hi⟩).val := by
  rw [← prefix_output_list]
  simp [List.getD_eq_getElem, List.getElem_ofFn, hi]

theorem prefix_record_getD (xs : List (Recorded C inputs)) (i : ℕ) (hi : i < inputCells C xs) :
    (inputCode C xs).getD i (Record.literal 0) =
      (prefixRecording C xs).code ⟨i, by simpa using hi⟩ := by
  rw [← prefix_record_list]
  simp [List.getD_eq_getElem, List.getElem_ofFn, prefix_cells, hi]

end Recorded

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
