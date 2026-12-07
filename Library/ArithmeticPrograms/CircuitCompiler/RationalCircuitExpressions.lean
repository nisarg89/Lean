import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilderBounds
import Mathlib.Tactic

/-!
# Expression construction front for the shared rational instruction arrays

Every expression is lowered to an actual `RationalCircuitProgram.Program` by
postorder append. The exact raw-fraction evaluation theorem, actual node count
and all-intermediate raw-width theorem are proved here once. The field module
constructs these finite expressions and bounds their explicit recurrences;
the arithmetic circuit compiler consumes only the resulting shared Program.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram

open FairDivision.FE
open scoped BigOperators

inductive Expression (inputs : ℕ) where
  | literal (q : ℚ)
  | coordinate (j : Fin inputs)
  | add (left right : Expression inputs)
  | sub (left right : Expression inputs)
  | mul (left right : Expression inputs)
  | div (left right : Expression inputs)
  | negate (arg : Expression inputs)
  | maximum (left right : Expression inputs)
  | minimum (left right : Expression inputs)
  | leq (left right : Expression inputs)
  | less (left right : Expression inputs)
  | equal (left right : Expression inputs)
  | select (condition left right : Expression inputs)
  | circuit (arity gates : ℕ) (C : BoolCircuit arity 1 gates)
      («scoped» : C.WellScoped) (args : Fin arity → Expression inputs)

namespace Expression

variable {inputs : ℕ}

def eval (input : Fin inputs → Fraction) : Expression inputs → Fraction
  | .literal q => .ofRat q
  | .coordinate j => input j
  | .add a b => (a.eval input).add (b.eval input)
  | .sub a b => (a.eval input).sub (b.eval input)
  | .mul a b => (a.eval input).mul (b.eval input)
  | .div a b => (a.eval input).div (b.eval input)
  | .negate a => (a.eval input).negate
  | .maximum a b => (a.eval input).maximum (b.eval input)
  | .minimum a b => (a.eval input).minimum (b.eval input)
  | .leq a b => .ofBool (decide ((a.eval input).value ≤ (b.eval input).value))
  | .less a b => .ofBool (decide ((a.eval input).value < (b.eval input).value))
  | .equal a b => .ofBool (decide ((a.eval input).value = (b.eval input).value))
  | .select c a b => .select (c.eval input) (a.eval input) (b.eval input)
  | .circuit _ _ C _ args => .ofBool (C.eval (fun j => ((args j).eval input).truth) 0)

def nodeCount : Expression inputs → ℕ
  | .literal _ | .coordinate _ => 1
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b => a.nodeCount + b.nodeCount + 1
  | .negate a => a.nodeCount + 1
  | .select c a b => c.nodeCount + a.nodeCount + b.nodeCount + 1
  | .circuit arity _ _ _ args => (∑ j : Fin arity, (args j).nodeCount) + 1

def operationCost : Expression inputs → ℕ
  | .literal _ | .coordinate _ => 1
  | .add a b | .sub a b | .mul a b | .div a b | .maximum a b | .minimum a b |
      .leq a b | .less a b | .equal a b => a.operationCost + b.operationCost + 1
  | .negate a => a.operationCost + 1
  | .select c a b => c.operationCost + a.operationCost + b.operationCost + 1
  | .circuit arity gates _ _ args => (∑ j : Fin arity, (args j).operationCost) + gates + 1

/-- Every intermediate width is included. Comparison outputs reset to one,
but their operand arrays remain charged by the maximum. -/
def rawWidthBudget (W0 : ℕ) : Expression inputs → ℕ
  | .literal q => max q.num.natAbs.size q.den.size + 2
  | .coordinate _ => max 1 W0
  | .add a b | .sub a b | .mul a b | .div a b =>
      a.rawWidthBudget W0 + b.rawWidthBudget W0 + 3
  | .negate a => a.rawWidthBudget W0
  | .maximum a b | .minimum a b | .leq a b | .less a b | .equal a b =>
      max (a.rawWidthBudget W0) (b.rawWidthBudget W0)
  | .select c a b => max (c.rawWidthBudget W0)
      (max (a.rawWidthBudget W0) (b.rawWidthBudget W0))
  | .circuit arity _ _ _ args =>
      (List.ofFn (fun j : Fin arity => (args j).rawWidthBudget W0)).foldr max 1

/-- A polynomially compositional tree-width recurrence. Sums add raw widths,
while tests, selections and Boolean calls take maxima of their children. -/
theorem rawWidthBudget_positive (W0 : ℕ) (e : Expression inputs) : 1 ≤ e.rawWidthBudget W0 := by
  induction e with
  | literal q => simp [rawWidthBudget]
  | coordinate j => exact le_max_left _ _
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
      simp only [rawWidthBudget]
      omega
  | negate a ha => exact ha
  | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb => exact ha.trans (le_max_left _ _)
  | select c a b hc ha hb => exact hc.trans (le_max_left _ _)
  | circuit arity gates C hScoped args ih =>
      have hFold : ∀ xs : List ℕ, 1 ≤ xs.foldr max 1 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => exact ih.trans (le_max_right _ _)
      exact hFold _

def binaryFragment
    (mk : ∀ {cells : ℕ}, Fin cells → Fin cells → Op inputs cells)
    (a b : Fragment inputs 1) : Fragment inputs 1 :=
  let p := a.parallel b
  p.emit (mk (p.program.output 0) (p.program.output 1))

def selectFragment (c a b : Fragment inputs 1) : Fragment inputs 1 :=
  let p := Fragment.collect 3 (fun j => Fin.cases c (Fin.cases a (fun _ => b)) j)
  p.emit (.select (p.program.output 0) (p.program.output 1) (p.program.output 2))

def compile : Expression inputs → Fragment inputs 1
  | .literal q => Fragment.literal inputs q
  | .coordinate j => Fragment.coordinate j
  | .add a b => binaryFragment Op.add a.compile b.compile
  | .sub a b => binaryFragment Op.sub a.compile b.compile
  | .mul a b => binaryFragment Op.mul a.compile b.compile
  | .div a b => binaryFragment Op.div a.compile b.compile
  | .negate a => let p := a.compile; p.emit (.negate (p.program.output 0))
  | .maximum a b => binaryFragment Op.maximum a.compile b.compile
  | .minimum a b => binaryFragment Op.minimum a.compile b.compile
  | .leq a b => binaryFragment Op.leq a.compile b.compile
  | .less a b => binaryFragment Op.less a.compile b.compile
  | .equal a b => binaryFragment Op.equal a.compile b.compile
  | .select c a b => selectFragment c.compile a.compile b.compile
  | .circuit arity gates C hScoped args =>
      let p := Fragment.collect arity (fun j => (args j).compile)
      p.emit (.circuit arity gates C hScoped p.program.output)

/-- Exact raw-fraction agreement with the shared instruction array. -/
theorem compile_eval (e : Expression inputs) (input : Fin inputs → Fraction) :
    e.compile.program.eval input 0 = e.eval input := by
  induction e with
  | literal q => exact Fragment.literal_eval inputs q input
  | coordinate j => exact Fragment.coordinate_eval j input
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      have hLeft : (a.compile.parallel b.compile).program.eval input 0 = a.eval input :=
        (Fragment.parallel_eval_left a.compile b.compile input (0 : Fin 1)).trans ha
      have hRight : (a.compile.parallel b.compile).program.eval input 1 = b.eval input :=
        (Fragment.parallel_eval_right a.compile b.compile input (0 : Fin 1)).trans hb
      simp only [Program.eval] at hLeft hRight
      simp only [compile, binaryFragment, Fragment.emit_eval, Op.eval, eval, hLeft, hRight]
  | negate a ha =>
      simp only [Program.eval] at ha
      simp only [compile, Fragment.emit_eval, Op.eval, eval, ha]
  | select c a b hc ha hb =>
      let f : Fin 3 → Fragment inputs 1 :=
        fun j => Fin.cases c.compile (Fin.cases a.compile (fun _ => b.compile)) j
      have hC : (Fragment.collect 3 f).program.eval input 0 = c.eval input :=
        (Fragment.collect_eval f input (0 : Fin 3)).trans hc
      have hA : (Fragment.collect 3 f).program.eval input 1 = a.eval input :=
        (Fragment.collect_eval f input (1 : Fin 3)).trans ha
      have hB : (Fragment.collect 3 f).program.eval input 2 = b.eval input :=
        (Fragment.collect_eval f input (2 : Fin 3)).trans hb
      simp only [Program.eval] at hC hA hB
      simp only [compile, selectFragment, Fragment.emit_eval, Op.eval, eval]
      change Fraction.select _ _ _ = Fraction.select _ _ _
      rw [hC, hA, hB]
  | circuit arity gates C hScoped args ih =>
      rw [compile, Fragment.emit_eval]
      have hArgs : (fun j =>
          ((Fragment.collect arity (fun k => (args k).compile)).program.eval input j).truth) =
          fun j => ((args j).eval input).truth := by
        funext j
        rw [Fragment.collect_eval, ih j]
      simpa only [Op.eval, eval, Program.eval] using
        congrArg (fun v => Fraction.ofBool (C.eval v 0)) hArgs

theorem compile_cells (e : Expression inputs) : e.compile.cells = e.nodeCount := by
  induction e with
  | literal q => rfl
  | coordinate j => rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      change a.compile.cells + b.compile.cells + 1 = a.nodeCount + b.nodeCount + 1
      rw [ha, hb]
  | negate a ha => simp [compile, ha, nodeCount]
  | select c a b hc ha hb => simp [compile, selectFragment, Fragment.collect_cells,
      Fin.sum_univ_succ, hc, ha, hb, nodeCount, Nat.add_assoc]
  | circuit arity gates C hScoped args ih => simp [compile, Fragment.collect_cells, ih, nodeCount]

private theorem foldr_max_le_of_mem {B : ℕ} (xs : List ℕ) (hB : 1 ≤ B)
    (h : ∀ z ∈ xs, z ≤ B) : xs.foldr max 1 ≤ B := by
  induction xs with
  | nil => exact hB
  | cons x xs ih =>
      exact max_le (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

private theorem le_foldr_max_of_mem {z : ℕ} (xs : List ℕ) (h : z ∈ xs) :
    z ≤ xs.foldr max 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- Syntactic width bounds for every physical intermediate of the compiled
array, including evaluated but unselected branches and Boolean comparisons. -/
theorem compile_rawBound (W0 : ℕ) (e : Expression inputs) :
    e.compile.RawBound W0 (e.rawWidthBudget W0) := by
  induction e with
  | literal q =>
      exact (Fragment.emit_rawBound (A := 1) (B := max q.num.natAbs.size q.den.size + 2)
        (Fragment.empty inputs) (.literal q)
        (Fragment.empty_rawBound inputs W0 1 (by omega)) (by exact le_rfl)).mono
          (by simp only [rawWidthBudget]; omega)
  | coordinate j =>
      exact (Fragment.emit_rawBound (A := 1) (B := max 1 W0)
        (Fragment.empty inputs) (.coordinate j)
        (Fragment.empty_rawBound inputs W0 1 (by omega))
        (by exact le_max_right 1 W0)).mono (max_le (le_max_left _ _) le_rfl)
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
      have hBoth := Fragment.parallel_rawBound a.compile b.compile ha hb
      have hLeft : (a.compile.parallel b.compile).program.widthAt W0
          ((a.compile.parallel b.compile).program.output 0) ≤ a.rawWidthBudget W0 := by
        change (a.compile.parallel b.compile).program.widthAt W0
          (Fin.castAdd b.compile.cells (a.compile.program.output 0)) ≤ a.rawWidthBudget W0
        rw [Fragment.parallel_widthAt_left]
        exact ha.2 _
      have hRight : (a.compile.parallel b.compile).program.widthAt W0
          ((a.compile.parallel b.compile).program.output 1) ≤ b.rawWidthBudget W0 := by
        change (a.compile.parallel b.compile).program.widthAt W0
          (Fin.natAdd a.compile.cells (b.compile.program.output 0)) ≤ b.rawWidthBudget W0
        rw [Fragment.parallel_widthAt_right]
        exact hb.2 _
      apply (Fragment.emit_rawBound (B := a.rawWidthBudget W0 + b.rawWidthBudget W0 + 3)
        _ _ hBoth ?_).mono
      · simp only [rawWidthBudget]
        exact max_le (by omega) le_rfl
      · exact Nat.add_le_add_right (Nat.add_le_add hLeft hRight) 3
  | negate a ha =>
      exact (Fragment.emit_rawBound (B := a.rawWidthBudget W0) _ _ ha
        (by exact ha.2 (a.compile.program.output 0))).mono (max_le le_rfl le_rfl)
  | maximum a b ha hb | minimum a b ha hb | leq a b ha hb | less a b ha hb | equal a b ha hb =>
      have hBoth := Fragment.parallel_rawBound a.compile b.compile ha hb
      apply (Fragment.emit_rawBound (B := max (a.rawWidthBudget W0) (b.rawWidthBudget W0))
        _ _ hBoth ?_).mono
      · exact max_le le_rfl le_rfl
      · first
        | exact max_le (hBoth.2 _) (hBoth.2 _)
        | exact hBoth.1
  | select c a b hc ha hb =>
      let B := max (c.rawWidthBudget W0) (max (a.rawWidthBudget W0) (b.rawWidthBudget W0))
      have hB : 1 ≤ B := (c.rawWidthBudget_positive W0).trans (le_max_left _ _)
      have hChildren := Fragment.collect_rawBound
        (fun j : Fin 3 => Fin.cases c.compile (Fin.cases a.compile (fun _ => b.compile)) j) hB
        (by
          intro j
          fin_cases j
          · exact hc.mono (le_max_left _ _)
          · exact ha.mono ((le_max_left _ _).trans (le_max_right _ _))
          · exact hb.mono ((le_max_right _ _).trans (le_max_right _ _)))
      exact (Fragment.emit_rawBound (B := B) _ _ hChildren
        (by exact max_le (hChildren.2 _) (hChildren.2 _))).mono (max_le le_rfl le_rfl)
  | circuit arity gates C hScoped args ih =>
      let B := (List.ofFn (fun j : Fin arity => (args j).rawWidthBudget W0)).foldr max 1
      have hB : 1 ≤ B := rawWidthBudget_positive W0 (.circuit arity gates C hScoped args)
      have hChildren := Fragment.collect_rawBound (fun j => (args j).compile) hB
        (fun j => (ih j).mono (le_foldr_max_of_mem _ (by simp)))
      exact (Fragment.emit_rawBound (B := B) _ _ hChildren
        (by exact hB)).mono (max_le le_rfl le_rfl)

theorem compile_rawWidth_le (W0 : ℕ) (e : Expression inputs) :
    e.compile.program.rawWidth W0 ≤ e.rawWidthBudget W0 :=
  Fragment.rawWidth_le_of_rawBound _ (compile_rawBound W0 e)

/-- All output coordinates are collected into one actual shared instruction
array; each expression has an exact scoped and bounded compilation. -/
def vectorCompile {outputs : ℕ} (f : Fin outputs → Expression inputs) : Fragment inputs outputs :=
  Fragment.collect outputs (fun j => (f j).compile)

theorem vectorCompile_eval {outputs : ℕ} (f : Fin outputs → Expression inputs)
    (input : Fin inputs → Fraction) (j : Fin outputs) :
    (vectorCompile f).program.eval input j = (f j).eval input := by
  rw [vectorCompile, Fragment.collect_eval, compile_eval]

end Expression

end FairDivision.Optimization.RationalCircuitProgram
