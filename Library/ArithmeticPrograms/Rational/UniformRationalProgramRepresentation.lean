import ArithmeticPrograms.Rational.UniformRationalProgramTable
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramPrimitives

/-!
# Exact records for the actual shared Program instructions

The relation below records the real predecessor/successor output restriction,
not an oracle call or a name for an unimplemented evaluator. Address relocation
commutes with the actual shared `Op.mapRefs`, so postorder concatenation can
be related instruction by instruction to the literal scoped Program.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalProgramTable

open RationalCircuitProgram
open FairDivision.FE
open FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

variable {N gs gp inputs a b outCount : ℕ}

inductive InstructionMatches (C : EOLCircuitPair N gs gp) : Record → Op inputs a → Prop
  | literal (q : ℚ) : InstructionMatches C (.literal q) (.literal q)
  | coordinate (j : Fin inputs) : InstructionMatches C (.coordinate j.val) (.coordinate j)
  | add (i j : Fin a) : InstructionMatches C (.binary addTag i.val j.val) (.add i j)
  | sub (i j : Fin a) : InstructionMatches C (.binary subTag i.val j.val) (.sub i j)
  | mul (i j : Fin a) : InstructionMatches C (.binary mulTag i.val j.val) (.mul i j)
  | div (i j : Fin a) : InstructionMatches C (.binary divTag i.val j.val) (.div i j)
  | negate (i : Fin a) : InstructionMatches C (.unary negateTag i.val) (.negate i)
  | maximum (i j : Fin a) : InstructionMatches C (.binary maximumTag i.val j.val) (.maximum i j)
  | minimum (i j : Fin a) : InstructionMatches C (.binary minimumTag i.val j.val) (.minimum i j)
  | leq (i j : Fin a) : InstructionMatches C (.binary leqTag i.val j.val) (.leq i j)
  | less (i j : Fin a) : InstructionMatches C (.binary lessTag i.val j.val) (.less i j)
  | equal (i j : Fin a) : InstructionMatches C (.binary equalTag i.val j.val) (.equal i j)
  | select (c i j : Fin a) : InstructionMatches C (.select c.val i.val j.val) (.select c i j)
  | successor (j : Fin N) (args : Fin N → Fin a) :
      InstructionMatches C (.pointerCall 0 j.val gs (List.ofFn (fun i => (args i).val)))
        (.circuit N gs (outputCircuit C.successor j) C.successorScoped args)
  | predecessor (j : Fin N) (args : Fin N → Fin a) :
      InstructionMatches C (.pointerCall 1 j.val gp (List.ofFn (fun i => (args i).val)))
        (.circuit N gp (outputCircuit C.predecessor j) C.predecessorScoped args)

local macro "relocate_using " h:term : tactic =>
  `(tactic| simpa (config := { decide := true }) [Record.relocate, Record.literal,
    Record.coordinate, Record.binary, Record.unary, Record.select, Record.pointerCall,
    relocateField, isReferenceField, Op.mapRefs, literalTag, coordinateTag, addTag, subTag,
    mulTag, divTag, negateTag, maximumTag, minimumTag, leqTag, lessTag, equalTag, selectTag,
    pointerTag, List.map_ofFn, Function.comp_def, *] using $h)

/-- Exact affine address shifting, including every actual pointer argument. -/
theorem InstructionMatches.mapRefs (C : EOLCircuitPair N gs gp) {r : Record} {op : Op inputs a}
    (h : InstructionMatches C r op) (offset : ℕ) (f : Fin a → Fin b)
    (hf : ∀ i, (f i).val = i.val + offset) :
    InstructionMatches C (r.relocate offset) (op.mapRefs f) := by
  cases h with
  | literal q =>
    have hm := InstructionMatches.literal (inputs := inputs) (a := b) (C := C) q
    relocate_using hm
  | coordinate j =>
    have hm := InstructionMatches.coordinate (inputs := inputs) (a := b) (C := C) j
    relocate_using hm
  | add i j =>
    have hm := InstructionMatches.add (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | sub i j =>
    have hm := InstructionMatches.sub (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | mul i j =>
    have hm := InstructionMatches.mul (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | div i j =>
    have hm := InstructionMatches.div (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | negate i =>
    have hm := InstructionMatches.negate (inputs := inputs) (a := b) (C := C) (f i)
    relocate_using hm
  | maximum i j =>
    have hm := InstructionMatches.maximum (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | minimum i j =>
    have hm := InstructionMatches.minimum (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | leq i j =>
    have hm := InstructionMatches.leq (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | less i j =>
    have hm := InstructionMatches.less (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | equal i j =>
    have hm := InstructionMatches.equal (inputs := inputs) (a := b) (C := C) (f i) (f j)
    relocate_using hm
  | select c i j =>
    have hm := InstructionMatches.select (inputs := inputs) (a := b) (C := C) (f c) (f i) (f j)
    relocate_using hm
  | successor j args =>
    have hm := InstructionMatches.successor (inputs := inputs) (a := b) (C := C) j (f ∘ args)
    relocate_using hm
  | predecessor j args =>
    have hm := InstructionMatches.predecessor (inputs := inputs) (a := b) (C := C) j (f ∘ args)
    relocate_using hm

@[simp] theorem Record.relocate_zero (r : Record) : r.relocate 0 = r := by
  cases r
  simp [Record.relocate, relocateField, List.map_id_fun]

/-- A concrete sidecar with the exact record of every actual instruction. -/
structure Recording (C : EOLCircuitPair N gs gp) (p : Fragment inputs outCount) where
  code : Fin p.cells → Record
  «matches» : ∀ i, InstructionMatches C (code i) (p.program.code i)

namespace Recording

variable (C : EOLCircuitPair N gs gp)

def empty : Recording C (Fragment.empty inputs) where
  code := Fin.elim0
  «matches» := fun i => i.elim0

def outputs {out out' : ℕ} {p : Fragment inputs out} (r : Recording C p) (f : Fin out' → Fin out) :
    Recording C (p.outputs f) where
  code := r.code
  «matches» := r.matches

def parallel {out₁ out₂ : ℕ} {p : Fragment inputs out₁} {q : Fragment inputs out₂}
    (r : Recording C p) (s : Recording C q) : Recording C (p.parallel q) where
  code := Fin.addCases (fun i => (r.code i).relocate 0) (fun i => (s.code i).relocate p.cells)
  «matches» := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fragment.parallel,Fin.addCases_left]
      exact (r.matches j).mapRefs C 0 (Fin.castAdd q.cells) (by intro k; simp)
    · simp only [Fragment.parallel,Fin.addCases_right]
      exact (s.matches j).mapRefs C p.cells (Fin.natAdd p.cells) (by intro k; simp; omega)

def append {out : ℕ} {p : Fragment inputs out} (r : Recording C p)
    (op : Op inputs p.cells) (record : Record) (h : InstructionMatches C record op) :
    Recording C (p.append op) where
  code := Fin.lastCases (record.relocate 0) (fun i => (r.code i).relocate 0)
  «matches» := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fragment.append,Fin.lastCases_last]
      exact h.mapRefs C 0 Fin.castSucc (by intro k; simp)
    · simp only [Fragment.append,Fin.lastCases_castSucc]
      exact (r.matches j).mapRefs C 0 Fin.castSucc (by intro k; simp)

def emit {out : ℕ} {p : Fragment inputs out} (r : Recording C p)
    (op : Op inputs p.cells) (record : Record) (h : InstructionMatches C record op) :
    Recording C (p.emit op) :=
  (r.append C op record h).outputs C (fun _ => Fin.last out)

def collect : (n : ℕ) → (f : Fin n → Fragment inputs 1) →
    (∀ j, Recording C (f j)) → Recording C (Fragment.collect n f)
  | 0, _, _ => empty C
  | n + 1, f, r =>
      let tail := collect n (fun j => f j.castSucc) (fun j => r j.castSucc)
      let joined := tail.parallel C (r (Fin.last n))
      joined.outputs C (Fin.cast (by omega))

/-- Canonical numeric values of the exact code and output references. -/
def values {out : ℕ} {p : Fragment inputs out} (r : Recording C p) : List ℕ :=
  UniformRationalProgramTable.values inputs N (List.ofFn (fun j => (p.program.output j).val))
    (List.ofFn r.code)

def Fits {out : ℕ} {p : Fragment inputs out} (r : Recording C p) (W : ℕ) : Prop :=
  ∀ v ∈ r.values C, v ≤ W

def encode {out : ℕ} {p : Fragment inputs out} (r : Recording C p) (W : ℕ) : List Bool :=
  UniformNatTable.encode W (r.values C)

/-- The sidecar's code theorem directly exposes every real Program
instruction; no proof reconstruction or semantic oracle is involved. -/
theorem code_exact {out : ℕ} {p : Fragment inputs out} (r : Recording C p) (i : Fin p.cells) :
    InstructionMatches C ((List.ofFn r.code)[i.val]'(by simpa only [List.length_ofFn] using i.isLt)) (p.program.code i) := by
  simpa using r.matches i

end Recording

/-- The public agreement predicate consumed by a uniform circuit compiler.
It includes actual code records and actual output references. -/
def Represents (C : EOLCircuitPair N gs gp) (p : Fragment inputs outCount) (word : List Bool) : Prop :=
  ∃ (r : Recording C p) (W : ℕ), word = r.encode C W ∧ r.Fits C W

end FairDivision.Optimization.UniformRationalProgramTable
