import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformMeaning
import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilderIdentity

/-!
# Exact instruction observations for uniform atomic template constructors

Each theorem identifies the real empty/collect/emit Program and every record
field produced by its actual FP constructor. Pointer instructions retain the
actual restricted P/S output and every argument address.

-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable UniformRationalPostorder
open Complexity
open FairDivision.FE

variable {N gs gp inputs : ℕ}
variable (C : EOLCircuitPair N gs gp)

private theorem literalRule_field (q : ℚ) (z : Word) (A i : ℕ) (hi : i < 11 + A) :
    literalRule (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
      (pair z (List.replicate i true)) = (Record.literal q).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [literalRule, Record.literal, Record.field, Record.scalar, literalTag]
  · simp [literalRule, Record.literal, Record.field, h, hi, literalTag,
      show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

/-- Actual numeric literal fields may be computed independently; this
canonical equation identifies their real rational literal. -/
def literal_describes (n A negative numerator denominator : Word → ℕ) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (q : ℚ)
    (hs : negative z = if q.num < 0 then 1 else 0)
    (hNum : numerator z = q.num.natAbs) (hDen : denominator z = q.den) :
    Describes C (Expression.compile (.literal q : Expression inputs))
      (UniformRationalPostorder.literal n A negative numerator denominator z) := by
  have hEmpty := Describes.empty C n A z hn hA
  refine Describes.emit C z hEmpty (.literal q) (.literal q) (.literal q) ?_
  intro i hi
  simpa [literalRule, hs, hNum, hDen] using literalRule_field q z N i hi

def coordinate_describes (n A index : Word → ℕ) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (j : Fin inputs) (hj : index z = j.val) :
    Describes C (Expression.compile (.coordinate j)) (UniformRationalPostorder.coordinate n A index z) := by
  have hEmpty := Describes.empty C n A z hn hA
  refine Describes.emit C z hEmpty (.coordinate j) (.coordinate j.val) (.coordinate j) ?_
  intro i hi
  by_cases h : i < 11
  · interval_cases i <;> simp [coordinateRule, Record.coordinate, Record.field, Record.scalar, coordinateTag, hj]
  · simp [coordinateRule, Record.coordinate, Record.field, h, hi, coordinateTag,
      show i ≠ 0 by omega, show i ≠ 4 by omega]

namespace Binary

def instruction {cells : ℕ} : Binary → Fin cells → Fin cells → Op inputs cells
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div
  | .maximum => .maximum | .minimum => .minimum
  | .leq => .leq | .less => .less | .equal => .equal

theorem «matches» (op : Binary) {cells : ℕ} (a b : Fin cells) :
    InstructionMatches C (.binary op.opcode a.val b.val) (op.instruction a b : Op inputs cells) := by
  cases op <;> first
  | exact .add _ _
  | exact .sub _ _
  | exact .mul _ _
  | exact .div _ _
  | exact .maximum _ _
  | exact .minimum _ _
  | exact .leq _ _
  | exact .less _ _
  | exact .equal _ _

end Binary

/-- Exact scalar binary rule, including its actual references. -/
private theorem binaryRule_field (opcode : ℕ) («prefix» : Word → Word) (z : Word) (A i : ℕ) (hi : i < 11 + A) :
    binaryRule opcode «prefix» (pair z (List.replicate i true)) =
      (Record.binary opcode (outputRef («prefix» z) 0) (outputRef («prefix» z) 1)).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [binaryRule, Record.binary, Record.field, Record.scalar]
  · simp [binaryRule, Record.binary, Record.field, h, hi,
      show i ≠ 0 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega]

def binary_describes (n A : Word → ℕ) (op : Binary) (f g : Word → Word) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (a b : Expression inputs)
    (ha : Describes C a.compile (f z)) (hb : Describes C b.compile (g z)) :
    Describes C (op.expression a b).compile
      (UniformRationalExpressionBuilders.binary n A op.opcode f g z) := by
  let family : Fin 2 → Fragment inputs 1 := Fin.cases a.compile (fun _ => b.compile)
  let «prefix» := UniformRationalPostorder.collect (UniformRationalExpressionBuilders.two f g) n A (fun _ => 2)
  have hPrefix : Describes C (Fragment.collect 2 family) («prefix» z) := by
    apply Describes.collect C 2 family _ n A (fun _ => 2) z hn hA rfl
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [child, UniformRationalExpressionBuilders.two, family] using ha
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      change Describes C b.compile _
      simpa [child, UniformRationalExpressionBuilders.two, family] using hb
  let p := Fragment.collect 2 family
  let actual : Op inputs p.cells := op.instruction (p.program.output 0) (p.program.output 1)
  let record := Record.binary op.opcode (p.program.output 0).val (p.program.output 1).val
  have hEmit := Describes.emit C (rule := binaryRule op.opcode «prefix») z hPrefix
    actual record (op.«matches» C _ _) (by
      intro i hi
      have h := binaryRule_field op.opcode «prefix» z N i hi
      have h₀ : outputRef («prefix» z) 0 = (p.program.output 0).val := hPrefix.output_eq 0
      have h₁ : outputRef («prefix» z) 1 = (p.program.output 1).val := hPrefix.output_eq 1
      rwa [h₀, h₁] at h)
  have hp : p = a.compile.parallel b.compile := Fragment.collect_two _ _
  have hProgram : (op.expression a b).compile = p.emit actual := by
    dsimp only [actual]
    rw [hp]
    cases op <;> rfl
  rw [hProgram]
  exact hEmit

private theorem unaryRule_field (opcode : ℕ) («prefix» : Word → Word) (z : Word) (A i : ℕ) (hi : i < 11 + A) :
    unaryRule opcode «prefix» (pair z (List.replicate i true)) =
      (Record.unary opcode (outputRef («prefix» z) 0)).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [unaryRule, Record.unary, Record.field, Record.scalar]
  · simp [unaryRule, Record.unary, Record.field, h, hi, show i ≠ 0 by omega, show i ≠ 4 by omega]

def negate_describes (f : Word → Word) (z : Word) (a : Expression inputs)
    (ha : Describes C a.compile (f z)) :
    Describes C (Expression.negate a).compile (UniformRationalExpressionBuilders.unary negateTag f z) := by
  refine Describes.emit C z ha (.negate (a.compile.program.output 0))
    (.unary negateTag (a.compile.program.output 0).val) (.negate _) ?_
  intro i hi
  have h₀ : outputRef (f z) 0 = (a.compile.program.output 0).val := ha.output_eq 0
  have h := unaryRule_field negateTag f z N i hi
  rwa [h₀] at h

private theorem selectRule_field («prefix» : Word → Word) (z : Word) (A i : ℕ) (hi : i < 11 + A) :
    selectRule «prefix» (pair z (List.replicate i true)) =
      (Record.select (outputRef («prefix» z) 0) (outputRef («prefix» z) 1) (outputRef («prefix» z) 2)).field A i := by
  by_cases h : i < 11
  · interval_cases i <;> simp [selectRule, Record.select, Record.field, Record.scalar, selectTag]
  · simp [selectRule, Record.select, Record.field, h, hi,
      show i ≠ 0 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega]

def select_describes (n A : Word → ℕ) (f g h : Word → Word) (z : Word)
    (hn : n z = inputs) (hA : A z = N) (c a b : Expression inputs)
    (hc : Describes C c.compile (f z)) (ha : Describes C a.compile (g z)) (hb : Describes C b.compile (h z)) :
    Describes C (Expression.select c a b).compile (UniformRationalExpressionBuilders.select n A f g h z) := by
  let family : Fin 3 → Fragment inputs 1 := Fin.cases c.compile (Fin.cases a.compile (fun _ => b.compile))
  let «prefix» := UniformRationalPostorder.collect (UniformRationalExpressionBuilders.three f g h) n A (fun _ => 3)
  have hp : Describes C (Fragment.collect 3 family) («prefix» z) := by
    apply Describes.collect C 3 family _ n A (fun _ => 3) z hn hA rfl
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [child, UniformRationalExpressionBuilders.three, family] using hc
    · refine Fin.cases ?_ (fun r => ?_) j
      · change Describes C a.compile _
        simpa [child, UniformRationalExpressionBuilders.three, family] using ha
      · have hr : r = 0 := Fin.eq_zero r
        subst r
        change Describes C b.compile _
        simpa [child, UniformRationalExpressionBuilders.three, family] using hb
  refine Describes.emit C z hp (.select _ _ _) (.select _ _ _) (.select _ _ _) ?_
  intro i hi
  let p := Fragment.collect 3 family
  have h₀ : outputRef («prefix» z) 0 = (p.program.output 0).val := hp.output_eq 0
  have h₁ : outputRef («prefix» z) 1 = (p.program.output 1).val := hp.output_eq 1
  have h₂ : outputRef («prefix» z) 2 = (p.program.output 2).val := hp.output_eq 2
  have h := selectRule_field «prefix» z N i hi
  rwa [h₀, h₁, h₂] at h

/-- Every real argument reference and actual restricted pointer output is
identified; the retained source's actual gate count supplies scalar field 8. -/
def pointer_describes (pred : Bool) (n A count tag output gates : Word → ℕ) (args : Word → Word)
    (z : Word) (hn : n z = inputs) (hA : A z = N) (hc : count z = N)
    (ht : tag z = if pred then 1 else 0) (j : Fin N) (ho : output z = j.val)
    (hg : gates z = if pred then gp else gs) (actualArgs : Fin N → Expression inputs)
    (hArgs : ∀ i : Fin N, Describes C (actualArgs i).compile (child args z i.val)) :
    Describes C
      (Expression.compile (if pred then Expression.circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped actualArgs
        else Expression.circuit N gs (outputCircuit C.successor j) C.successorScoped actualArgs))
      (UniformRationalExpressionBuilders.pointer n A count tag output gates args z) := by
  let family := fun i : Fin N => (actualArgs i).compile
  let «prefix» := UniformRationalPostorder.collect args n A count
  have hp := Describes.collect C N family args n A count z hn hA hc hArgs
  let p := Fragment.collect N family
  have hRule (i : ℕ) (hi : i < 11 + N) :
      pointerRule «prefix» tag output gates (pair z (List.replicate i true)) =
        (Record.pointerCall (if pred then 1 else 0) j.val (if pred then gp else gs)
          (List.ofFn (fun a => (p.program.output a).val))).field N i := by
    by_cases hSmall : i < 11
    · interval_cases i <;> simp [pointerRule, Record.pointerCall, Record.field, Record.scalar,
        hc, ht, ho, hg, «prefix», hp.outputs_eq, pointerTag]
    · have hIndex : i - 11 < N := by omega
      simp [pointerRule, Record.pointerCall, Record.field, hSmall, hi, hIndex, ht, ho, hg,
        Nat.le_of_not_gt hSmall,
        hp.output_eq ⟨i - 11, hIndex⟩, List.getD_eq_getElem, List.getElem_ofFn, pointerTag,
        show i ≠ 0 by omega, show i ≠ 7 by omega, show i ≠ 8 by omega,
        show i ≠ 9 by omega, show i ≠ 10 by omega] <;>
        exact hp.output_eq ⟨i - 11, hIndex⟩
  cases pred
  · exact Describes.emit C z hp (.circuit N gs (outputCircuit C.successor j) C.successorScoped p.program.output)
      (.pointerCall 0 j.val gs (List.ofFn (fun a => (p.program.output a).val))) (.successor j _) hRule
  · exact Describes.emit C z hp (.circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped p.program.output)
      (.pointerCall 1 j.val gp (List.ofFn (fun a => (p.program.output a).val))) (.predecessor j _) hRule

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
