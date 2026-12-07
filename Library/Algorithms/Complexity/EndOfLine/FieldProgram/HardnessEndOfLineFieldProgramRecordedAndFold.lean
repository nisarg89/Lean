import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramRecordedCollection

/-!
# Constructive exact postorder of the finite conjunction fold

Every conjunction is the literal `select condition rest 0`, including its
own false literal. The exact record shape retains all those nodes.

-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable
open FairDivision.FE

variable {N gs gp inputs : ℕ}
variable (C : EOLCircuitPair N gs gp)

@[simp] theorem Record.relocate_select (c a b offset : ℕ) :
    (Record.select c a b).relocate offset = Record.select (c + offset) (a + offset) (b + offset) := by
  simp [Record.select, Record.relocate, relocateField, isReferenceField, selectTag, pointerTag]

namespace Recorded

private abbrev andPrefix (a b : Recorded C inputs) : Fragment inputs 3 :=
  «prefix» C [a, b, literal C 0]

private abbrev andInstruction (p : Fragment inputs 3) : Op inputs p.cells :=
  .select (p.program.output 0) (p.program.output 1) (p.program.output 2)

private theorem andCompile_eq (a b : Recorded C inputs) :
    (Expression.select a.expression b.expression (.literal 0)).compile =
      (andPrefix C a b).emit (andInstruction (andPrefix C a b)) := by
  apply congrArg (fun p : Fragment inputs 3 => p.emit (andInstruction p))
  apply congrArg (Fragment.collect 3)
  funext i
  fin_cases i <;> rfl

private def castRecording {n : ℕ} {p q : Fragment inputs n}
    (h : p = q) (r : Recording C p) : Recording C q := h ▸ r

def boolAnd (a b : Recorded C inputs) : Recorded C inputs where
  expression := .select a.expression b.expression (.literal 0)
  recording := by
    let p := andPrefix C a b
    let r := prefixRecording C [a, b, literal C (inputs := inputs) 0]
    exact castRecording C (andCompile_eq C a b).symm
      (r.emit C (andInstruction p)
        (.select (p.program.output 0).val (p.program.output 1).val (p.program.output 2).val) (.select _ _ _))

@[simp] theorem cells_boolAnd (a b : Recorded C inputs) :
    (boolAnd C a b).cells C = a.cells C + b.cells C + 2 := by
  change (Expression.select a.expression b.expression (.literal 0)).compile.cells = _
  rw [andCompile_eq C a b, Fragment.emit_cells]
  simp [andPrefix, inputCells, Nat.add_assoc]

@[simp] theorem output_boolAnd (a b : Recorded C inputs) :
    (boolAnd C a b).output C = a.cells C + b.cells C + 1 := by
  change ((Expression.select a.expression b.expression (.literal 0)).compile.program.output 0).val = _
  rw [andCompile_eq C a b]
  have hLast : ((andPrefix C a b).emit (andInstruction (andPrefix C a b))).program.output 0 =
      Fin.last (andPrefix C a b).cells := by
    change Fin.lastCases (motive := fun _ : Fin (3 + 1) => Fin ((andPrefix C a b).cells + 1))
      (Fin.last (andPrefix C a b).cells) (fun j => ((andPrefix C a b).program.output j).castSucc)
      (Fin.last 3) = _
    rw [Fin.lastCases_last]
  rw [hLast]
  simp [andPrefix, inputCells, Nat.add_assoc]

private theorem recordCode_change {n : ℕ} {p q : Fragment inputs n}
    (h : p = q) (r : Recording C p) : List.ofFn (castRecording C h r).code = List.ofFn r.code := by
  cases h
  rfl

@[simp] theorem code_boolAnd (a b : Recorded C inputs) :
    (boolAnd C a b).code C = a.code C ++ (b.code C).map (Record.relocate (a.cells C)) ++
      [Record.literal 0, Record.select (a.output C) (b.output C + a.cells C) (a.cells C + b.cells C)] := by
  change List.ofFn ((boolAnd C a b).recording.code) = _
  unfold boolAnd
  rw [recordCode_change C, code_emit C, prefix_record_list C]
  have h₀ := prefix_output_getD C [a, b, literal C (inputs := inputs) 0] 0 (by simp)
  have h₁ := prefix_output_getD C [a, b, literal C (inputs := inputs) 0] 1 (by simp)
  have h₂ := prefix_output_getD C [a, b, literal C (inputs := inputs) 0] 2 (by simp)
  change _ = ((«prefix» C [a, b, literal C 0]).program.output 0).val at h₀
  change _ = ((«prefix» C [a, b, literal C 0]).program.output 1).val at h₁
  change _ = ((«prefix» C [a, b, literal C 0]).program.output 2).val at h₂
  change inputCode C [a, b, literal C 0] ++
    [.select ((«prefix» C [a, b, literal C 0]).program.output 0).val
      ((«prefix» C [a, b, literal C 0]).program.output 1).val
      ((«prefix» C [a, b, literal C 0]).program.output 2).val] = _
  rw [← h₀, ← h₁, ← h₂]
  simp [inputCode, inputRefs, Nat.add_comm, Nat.add_left_comm]

def andTailCode (seed : ℕ) : List ℕ → List Record
  | [] => []
  | r :: refs => andTailCode seed refs ++
      [Record.literal 0, Record.select r (seed + 2 * refs.length) (seed + 2 * refs.length + 1)]

@[simp] theorem andTailCode_length (seed : ℕ) (refs : List ℕ) :
    (andTailCode seed refs).length = 2 * refs.length := by
  induction refs <;> simp [andTailCode, *] <;> omega

theorem andTailCode_shift (seed offset : ℕ) (refs : List ℕ) :
    (andTailCode seed refs).map (Record.relocate offset) =
      andTailCode (seed + offset) (refs.map (· + offset)) := by
  induction refs with
  | nil => rfl
  | cons r refs ih =>
      simp [andTailCode, ih, List.map_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem andTailCode_getD_zero (seed : ℕ) (refs : List ℕ) (t : ℕ) (ht : t < refs.length) :
    (andTailCode seed refs).getD (2 * t) (Record.literal 0) = Record.literal 0 := by
  induction refs generalizing t with
  | nil => simp at ht
  | cons r refs ih =>
      by_cases hBefore : t < refs.length
      · rw [andTailCode, List.getD_append _ _ _ _ (by simp; omega)]
        exact ih t hBefore
      · have hEq : t = refs.length := by simp only [List.length_cons] at ht; omega
        subst t
        rw [andTailCode, List.getD_append_right _ _ _ _ (by simp)]
        simp [andTailCode_length, List.getD_cons_zero]

theorem andTailCode_getD_select (seed : ℕ) (refs : List ℕ) (t : ℕ) (ht : t < refs.length) :
    (andTailCode seed refs).getD (2 * t + 1) (Record.literal 0) =
      Record.select (refs.getD (refs.length - 1 - t) 0) (seed + 2 * t) (seed + 2 * t + 1) := by
  induction refs generalizing t with
  | nil => simp at ht
  | cons r refs ih =>
      by_cases hBefore : t < refs.length
      · rw [andTailCode, List.getD_append _ _ _ _ (by simp; omega), ih t hBefore]
        simp only [List.length_cons]
        rw [show refs.length + 1 - 1 - t = (refs.length - 1 - t) + 1 by omega,
          List.getD_cons_succ]
      · have hEq : t = refs.length := by simp only [List.length_cons] at ht; omega
        subst t
        rw [andTailCode, List.getD_append_right _ _ _ _ (by simp)]
        simp [andTailCode_length, List.getD_cons_zero, List.getD_cons_succ]

def andFold (xs : List (Recorded C inputs)) : Recorded C inputs :=
  xs.foldr (Recorded.boolAnd C) (Recorded.literal C 1)

@[simp] theorem expression_andFold (xs : List (Recorded C inputs)) :
    (andFold C xs).expression = FieldProgram.allList (xs.map Recorded.expression) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change Expression.select a.expression (andFold C xs).expression (.literal 0) = _
      rw [ih]
      rfl

@[simp] theorem cells_andFold (xs : List (Recorded C inputs)) :
    (andFold C xs).cells C = inputCells C xs + 1 + 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change (boolAnd C a (andFold C xs)).cells C = _
      rw [cells_boolAnd, ih, inputCells_cons, List.length_cons]
      omega

@[simp] theorem output_andFold (xs : List (Recorded C inputs)) :
    (andFold C xs).output C = inputCells C xs + 2 * xs.length := by
  cases xs with
  | nil => rfl
  | cons a xs =>
      change (boolAnd C a (andFold C xs)).output C = _
      rw [output_boolAnd, cells_andFold, inputCells_cons, List.length_cons]
      omega

theorem code_andFold (xs : List (Recorded C inputs)) :
    (andFold C xs).code C = inputCode C xs ++ [Record.literal 1] ++
      andTailCode (inputCells C xs) (inputRefs C xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change (boolAnd C a (andFold C xs)).code C = _
      rw [code_boolAnd, ih]
      simp only [List.map_append, List.map_cons, List.map_nil, Record.relocate_literal,
        inputCode, inputCells_cons, inputRefs, andTailCode, output_andFold, cells_andFold,
        List.length_map, inputRefs_length]
      rw [andTailCode_shift]
      simp [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem andFold_code_lookup (xs : List (Recorded C inputs)) (row : ℕ)
    (hRow : row < (andFold C xs).cells C) :
    (andFold C xs).recording.code ⟨row, hRow⟩ =
      ((andFold C xs).code C).getD row (Record.literal 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [code_length] using hRow)]
  simp only [code, List.getElem_ofFn]

theorem andFold_record_old (xs : List (Recorded C inputs)) (row : ℕ) (hr : row < inputCells C xs) :
    (andFold C xs).recording.code ⟨row, by
      change row < cells C (andFold C xs)
      rw [cells_andFold]
      omega⟩ =
      (prefixRecording C xs).code ⟨row, by simpa using hr⟩ := by
  rw [andFold_code_lookup C xs row (by rw [cells_andFold]; omega), code_andFold, List.append_assoc,
    List.getD_append _ _ _ _ (by simpa using hr)]
  exact prefix_record_getD C xs row hr

theorem andFold_record_seed (xs : List (Recorded C inputs)) :
    (andFold C xs).recording.code ⟨inputCells C xs, by
      change inputCells C xs < cells C (andFold C xs)
      rw [cells_andFold]
      omega⟩ = Record.literal 1 := by
  rw [andFold_code_lookup C xs _ (by rw [cells_andFold]; omega), code_andFold, List.getD_append _ _ _ _ (by simp),
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [inputCode_length, Nat.sub_self, List.getD_cons_zero]

theorem andFold_record_zero (xs : List (Recorded C inputs)) (t : ℕ) (ht : t < xs.length) :
    (andFold C xs).recording.code ⟨inputCells C xs + 1 + 2 * t, by
      change inputCells C xs + 1 + 2 * t < cells C (andFold C xs)
      rw [cells_andFold]
      omega⟩ = Record.literal 0 := by
  rw [andFold_code_lookup C xs _ (by rw [cells_andFold]; omega), code_andFold, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, inputCode_length, List.length_singleton]
  rw [show inputCells C xs + 1 + 2 * t - (inputCells C xs + 1) = 2 * t by omega]
  exact andTailCode_getD_zero (inputCells C xs) (inputRefs C xs) t (by simpa using ht)

theorem andFold_record_select (xs : List (Recorded C inputs)) (t : ℕ) (ht : t < xs.length) :
    (andFold C xs).recording.code ⟨inputCells C xs + 2 + 2 * t, by
      change inputCells C xs + 2 + 2 * t < cells C (andFold C xs)
      rw [cells_andFold]
      omega⟩ =
      Record.select ((«prefix» C xs).program.output ⟨xs.length - 1 - t, by omega⟩).val
        (inputCells C xs + 2 * t) (inputCells C xs + 2 * t + 1) := by
  rw [andFold_code_lookup C xs _ (by rw [cells_andFold]; omega), code_andFold, List.getD_append_right _ _ _ _ (by simp <;> omega)]
  simp only [List.length_append, inputCode_length, List.length_singleton]
  rw [show inputCells C xs + 2 + 2 * t - (inputCells C xs + 1) = 2 * t + 1 by omega]
  have h := andTailCode_getD_select (inputCells C xs) (inputRefs C xs) t (by simpa using ht)
  rw [inputRefs_length, prefix_output_getD C xs _ (by omega)] at h
  exact h

end Recorded

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
