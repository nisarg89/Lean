import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramArithmetic
import Mathlib.Tactic

/-!
# Compositional builders for the shared scoped rational program

The builders append real instruction arrays and translate finite references.
They do not introduce another execution model. An expression front is compiled
by these operations into the same `RationalCircuitProgram.Program` consumed
by the verified arithmetic circuit compiler. Parallel blocks read the same
input coordinates and occupy disjoint consecutive address intervals.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open FairDivision.FE
open scoped BigOperators

/-- Renaming touches only actual earlier-cell references. -/
def Op.mapRefs {inputs a b : ℕ} (f : Fin a → Fin b) : Op inputs a → Op inputs b
  | .literal q => .literal q
  | .coordinate j => .coordinate j
  | .add x y => .add (f x) (f y)
  | .sub x y => .sub (f x) (f y)
  | .mul x y => .mul (f x) (f y)
  | .div x y => .div (f x) (f y)
  | .negate x => .negate (f x)
  | .maximum x y => .maximum (f x) (f y)
  | .minimum x y => .minimum (f x) (f y)
  | .leq x y => .leq (f x) (f y)
  | .less x y => .less (f x) (f y)
  | .equal x y => .equal (f x) (f y)
  | .select c x y => .select (f c) (f x) (f y)
  | .circuit arity gates C «scoped» args => .circuit arity gates C «scoped» (f ∘ args)

@[simp] theorem Op.eval_mapRefs {inputs a b : ℕ} (f : Fin a → Fin b) (op : Op inputs a)
    (input : Fin inputs → Fraction) (cell : Fin b → Fraction) :
    (op.mapRefs f).eval input cell = op.eval input (cell ∘ f) := by
  cases op <;> rfl

@[simp] theorem Op.references_mapRefs {inputs a b : ℕ}
    (f : Fin a → Fin b) (op : Op inputs a) :
    (op.mapRefs f).references = op.references.map f := by
  cases op <;> simp [Op.mapRefs, Op.references, Function.comp_def, List.map_ofFn]

@[simp] theorem Op.widthBudget_mapRefs {inputs a b : ℕ}
    (f : Fin a → Fin b) (op : Op inputs a) (W0 : ℕ) (W : Fin b → ℕ) :
    (op.mapRefs f).widthBudget W0 W = op.widthBudget W0 (W ∘ f) := by
  cases op <;> rfl

@[simp] theorem Op.operationCost_mapRefs {inputs a b : ℕ}
    (f : Fin a → Fin b) (op : Op inputs a) :
    (op.mapRefs f).operationCost = op.operationCost := by
  cases op <;> rfl

/-- A finite initialized straight-line fragment with actual scoped code. -/
structure Fragment (inputs outputs : ℕ) where
  cells : ℕ
  program : Program inputs outputs cells
  «scoped» : program.WellScoped

private theorem evalCell_code_congr {inputs outputsA outputsB cells : ℕ}
    (p : Program inputs outputsA cells) (q : Program inputs outputsB cells)
    (hCode : p.code = q.code) (input : Fin inputs → Fraction) (i : Fin cells) :
    p.evalCell input i = q.evalCell input i := by
  induction i using WellFounded.induction (measure (fun j : Fin cells => j.val)).wf with
  | h i ih =>
      conv_lhs => rw [Program.evalCell]
      conv_rhs => rw [Program.evalCell]
      rw [hCode]
      apply Op.eval_congr
      intro j hj
      by_cases hlt : j.val < i.val
      · simpa only [dif_pos hlt] using ih j hlt
      · simp only [dif_neg hlt]

namespace Fragment

def empty (inputs : ℕ) : Fragment inputs 0 where
  cells := 0
  program := ⟨Fin.elim0, Fin.elim0⟩
  «scoped» := fun i => Fin.elim0 i

/-- Outputs may be aliased without changing any instruction or intermediate. -/
def outputs {inputs a b : ℕ} (p : Fragment inputs a) (out : Fin b → Fin a) : Fragment inputs b where
  cells := p.cells
  program := ⟨p.program.code, p.program.output ∘ out⟩
  «scoped» := p.scoped

/-- Two independently built arrays occupy consecutive intervals. -/
def parallel {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b) : Fragment inputs (a + b) where
  cells := p.cells + q.cells
  program := {
    code := Fin.addCases
      (fun i => (p.program.code i).mapRefs (Fin.castAdd q.cells))
      (fun i => (q.program.code i).mapRefs (Fin.natAdd p.cells))
    output := Fin.addCases
      (fun j => Fin.castAdd q.cells (p.program.output j))
      (fun j => Fin.natAdd p.cells (q.program.output j)) }
  «scoped» := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro ref hRef
      change ref ∈ (show Op inputs (p.cells + q.cells) from Fin.addCases
        (fun l : Fin p.cells => (p.program.code l).mapRefs (Fin.castAdd q.cells))
        (fun r : Fin q.cells => (q.program.code r).mapRefs (Fin.natAdd p.cells))
        (Fin.castAdd q.cells j)).references at hRef
      simp only [Fin.addCases_left, Op.references_mapRefs] at hRef
      obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRef
      simpa only [Fin.val_castAdd] using (p.scoped j old hOld)
    · intro ref hRef
      change ref ∈ (show Op inputs (p.cells + q.cells) from Fin.addCases
        (fun l : Fin p.cells => (p.program.code l).mapRefs (Fin.castAdd q.cells))
        (fun r : Fin q.cells => (q.program.code r).mapRefs (Fin.natAdd p.cells))
        (Fin.natAdd p.cells j)).references at hRef
      simp only [Fin.addCases_right, Op.references_mapRefs] at hRef
      obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRef
      simpa only [Fin.val_natAdd] using
        (Nat.add_lt_add_left (q.scoped j old hOld) p.cells)

/-- Append one real instruction whose arguments are existing cell addresses. -/
def append {inputs outputs : ℕ} (p : Fragment inputs outputs) (op : Op inputs p.cells) :
    Fragment inputs (outputs + 1) where
  cells := p.cells + 1
  program := {
    code := Fin.lastCases (op.mapRefs Fin.castSucc)
      (fun i => (p.program.code i).mapRefs Fin.castSucc)
    output := Fin.lastCases (Fin.last p.cells)
      (fun j => Fin.castSucc (p.program.output j)) }
  «scoped» := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro ref hRef
      change ref ∈ (show Op inputs (p.cells + 1) from Fin.lastCases (op.mapRefs Fin.castSucc)
        (fun l : Fin p.cells => (p.program.code l).mapRefs Fin.castSucc)
        (Fin.last p.cells)).references at hRef
      simp only [Fin.lastCases_last, Op.references_mapRefs] at hRef
      obtain ⟨old, _, rfl⟩ := List.mem_map.mp hRef
      simpa only [Fin.val_castSucc, Fin.val_last] using old.isLt
    · intro ref hRef
      change ref ∈ (show Op inputs (p.cells + 1) from Fin.lastCases (op.mapRefs Fin.castSucc)
        (fun l : Fin p.cells => (p.program.code l).mapRefs Fin.castSucc)
        j.castSucc).references at hRef
      simp only [Fin.lastCases_castSucc, Op.references_mapRefs] at hRef
      obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hRef
      simpa only [Fin.val_castSucc] using (p.scoped j old hOld)

/-- Keep the appended result as the sole output, retaining all actual code. -/
def emit {inputs outputs : ℕ} (p : Fragment inputs outputs) (op : Op inputs p.cells) :
    Fragment inputs 1 :=
  (p.append op).outputs (fun _ => Fin.last outputs)

/-- One real input or literal node. -/
def literal (inputs : ℕ) (q : ℚ) : Fragment inputs 1 := (empty inputs).emit (.literal q)

def coordinate {inputs : ℕ} (j : Fin inputs) : Fragment inputs 1 :=
  (empty inputs).emit (.coordinate j)

/-- Finite unrolling of a family of one-output fragments. No data-dependent
loop or exponential enumeration is introduced by the array builder. -/
def collect {inputs : ℕ} : (n : ℕ) → (Fin n → Fragment inputs 1) → Fragment inputs n
  | 0, _ => empty inputs
  | n + 1, f =>
      let tail := collect n (fun j => f j.castSucc)
      let pair := tail.parallel (f (Fin.last n))
      pair.outputs (Fin.cast (by omega))

@[simp] theorem outputs_eval {inputs a b : ℕ} (p : Fragment inputs a) (out : Fin b → Fin a)
    (input : Fin inputs → Fraction) (j : Fin b) :
    (p.outputs out).program.eval input j = p.program.eval input (out j) := by
  unfold Program.eval
  exact evalCell_code_congr (p.outputs out).program p.program rfl input _

/-- Direct evaluation equality for the left consecutive code interval. -/
theorem parallel_evalCell_left {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (input : Fin inputs → Fraction) (i : Fin p.cells) :
    (p.parallel q).program.evalCell input (Fin.castAdd q.cells i) = p.program.evalCell input i := by
  induction i using WellFounded.induction (measure (fun j : Fin p.cells => j.val)).wf with
  | h i ih =>
      erw [Program.evalCell_eq _ (p.parallel q).scoped, Program.evalCell_eq _ p.scoped]
      simp only [parallel, Fin.addCases_left, Op.eval_mapRefs]
      apply Op.eval_congr
      intro j hj
      exact ih j (p.scoped i j hj)

theorem parallel_evalCell_right {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (input : Fin inputs → Fraction) (i : Fin q.cells) :
    (p.parallel q).program.evalCell input (Fin.natAdd p.cells i) = q.program.evalCell input i := by
  induction i using WellFounded.induction (measure (fun j : Fin q.cells => j.val)).wf with
  | h i ih =>
      erw [Program.evalCell_eq _ (p.parallel q).scoped, Program.evalCell_eq _ q.scoped]
      simp only [parallel, Fin.addCases_right, Op.eval_mapRefs]
      apply Op.eval_congr
      intro j hj
      exact ih j (q.scoped i j hj)

@[simp] theorem parallel_eval_left {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (input : Fin inputs → Fraction) (i : Fin a) :
    (p.parallel q).program.eval input (Fin.castAdd b i) = p.program.eval input i := by
  simpa only [Program.eval, parallel, Fin.addCases_left] using
    parallel_evalCell_left p q input (p.program.output i)

@[simp] theorem parallel_eval_right {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b)
    (input : Fin inputs → Fraction) (i : Fin b) :
    (p.parallel q).program.eval input (Fin.natAdd a i) = q.program.eval input i := by
  simpa only [Program.eval, parallel, Fin.addCases_right] using
    parallel_evalCell_right p q input (q.program.output i)

theorem append_evalCell_old {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (input : Fin inputs → Fraction) (i : Fin p.cells) :
    (p.append op).program.evalCell input i.castSucc = p.program.evalCell input i := by
  induction i using WellFounded.induction (measure (fun j : Fin p.cells => j.val)).wf with
  | h i ih =>
      erw [Program.evalCell_eq _ (p.append op).scoped, Program.evalCell_eq _ p.scoped]
      simp only [append, Fin.lastCases_castSucc, Op.eval_mapRefs]
      apply Op.eval_congr
      intro j hj
      exact ih j (p.scoped i j hj)

/-- The new final address evaluates precisely the instruction supplied by
its constructor on the old array's actual previously computed raw fields. -/
theorem emit_eval {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) (input : Fin inputs → Fraction) :
    (p.emit op).program.eval input 0 = op.eval input (p.program.evalCell input) := by
  calc
    (p.emit op).program.eval input 0 =
        (p.append op).program.eval input (Fin.last outputs) :=
      outputs_eval (p.append op) (fun _ : Fin 1 => Fin.last outputs) input 0
    _ = op.eval input (p.program.evalCell input) := by
      unfold Program.eval
      have hOutput : (p.append op).program.output (Fin.last outputs) = Fin.last p.cells := by
        simp only [append, Fin.lastCases_last]
      erw [hOutput]
      erw [Program.evalCell_eq _ (p.append op).scoped]
      simp only [append, Fin.lastCases_last, Op.eval_mapRefs]
      apply Op.eval_congr
      intro j hj
      exact append_evalCell_old p op input j

@[simp] theorem literal_eval (inputs : ℕ) (q : ℚ) (input : Fin inputs → Fraction) :
    (literal inputs q).program.eval input 0 = Fraction.ofRat q :=
  emit_eval _ _ _

@[simp] theorem coordinate_eval {inputs : ℕ} (j : Fin inputs) (input : Fin inputs → Fraction) :
    (coordinate j).program.eval input 0 = input j := emit_eval _ _ _

/-- Family collection preserves every actual raw fraction, not only its value. -/
theorem collect_eval {inputs n : ℕ} (f : Fin n → Fragment inputs 1)
    (input : Fin inputs → Fraction) (j : Fin n) :
    (collect n f).program.eval input j = (f j).program.eval input 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      have hLast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
        apply Fin.ext
        rfl
      have hCast (k : Fin n) : Fin.castAdd 1 k = k.castSucc := by
        apply Fin.ext
        rfl
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa only [collect, outputs_eval, Fin.cast_refl, id, hLast, hCast] using
          (parallel_eval_right (collect n (fun j => f j.castSucc))
            (f (Fin.last n)) input (0 : Fin 1))
      · simpa only [collect, outputs_eval, Fin.cast_refl, id, hLast, hCast] using
          (parallel_eval_left (collect n (fun j => f j.castSucc))
            (f (Fin.last n)) input k).trans (ih (fun j => f j.castSucc) k)

@[simp] theorem parallel_cells {inputs a b : ℕ} (p : Fragment inputs a) (q : Fragment inputs b) :
    (p.parallel q).cells = p.cells + q.cells := rfl

@[simp] theorem append_cells {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) : (p.append op).cells = p.cells + 1 := rfl

@[simp] theorem emit_cells {inputs outputs : ℕ} (p : Fragment inputs outputs)
    (op : Op inputs p.cells) : (p.emit op).cells = p.cells + 1 := rfl

@[simp] theorem collect_cells {inputs n : ℕ} (f : Fin n → Fragment inputs 1) :
    (collect n f).cells = ∑ j : Fin n, (f j).cells := by
  induction n with
  | zero => simp [collect, empty]
  | succ n ih => simp [collect, outputs, ih, Fin.sum_univ_castSucc]

end Fragment

end FairDivision.Optimization.RationalCircuitProgram
