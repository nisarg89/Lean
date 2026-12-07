import ArithmeticPrograms.CircuitCompiler.UniformCompilerCorrectness
import ArithmeticPrograms.CircuitCompiler.RationalAIGInstructionCorrectness

/-!
# Fixed uniform source templates for every rational instruction

Metadata field 0 is the working width U. Fields 1,2,3 retain the literal
sign/numerator/denominator, or the actual Boolean-call fanin in field 1.
Three operand register blocks begin at field 4, each with stride 1+2U:
negative fanin, U numerator fanins, U denominator fanins.

Every arithmetic instruction is the same bounded signed-fraction macro as
RationalAIGInstruction.expression. Program cells remain shared registers.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionTemplate

open UniformCompilerTemplate AIGExpression RationalCircuitProgram

structure FractionTemplate where
  negative : Template .bit
  numerator : Template .word
  denominator : Template .word

def U : Number := .slot (.literal 0)
def stride : Number := .add (.literal 1) (.mul (.literal 2) U)
def base (i : ℕ) : Number := .add (.literal 4) (.mul (.literal i) stride)

def atom (i : ℕ) : FractionTemplate :=
  ⟨.bitAtom (base i), .wordAtom (.add (base i) (.literal 1)),
    .wordAtom (.add (.add (base i) (.literal 1)) U)⟩

def zero : FractionTemplate := ⟨.literalBit false, .literalWord (.literal 0), .literalWord (.literal 1)⟩
def one : FractionTemplate := ⟨.literalBit false, .literalWord (.literal 1), .literalWord (.literal 1)⟩

def literal : FractionTemplate :=
  ⟨.bitAtom (.literal 1), .literalWord (.slot (.literal 2)), .literalWord (.slot (.literal 3))⟩

def negate (a : FractionTemplate) : FractionTemplate := { a with negative := .not a.negative }

def select (c : Template .bit) (a b : FractionTemplate) : FractionTemplate :=
  ⟨.ite c a.negative b.negative, .ite c a.numerator b.numerator,
    .ite c a.denominator b.denominator⟩

def ofBool (c : Template .bit) : FractionTemplate :=
  ⟨.literalBit false, .ite c (.literalWord (.literal 1)) (.literalWord (.literal 0)),
    .literalWord (.literal 1)⟩

def truth (a : FractionTemplate) : Template .bit := .not (.binary .eq a.numerator (.literalWord (.literal 0)))

def add (a b : FractionTemplate) : FractionTemplate :=
  let A := Template.binary .mul a.numerator b.denominator
  let B := Template.binary .mul b.numerator a.denominator
  let same := Template.binary .beq a.negative b.negative
  let smaller := Template.binary .lt A B
  ⟨.ite same a.negative (.ite smaller b.negative a.negative),
    .ite same (.binary .add A B) (.ite smaller (.binary .sub B A) (.binary .sub A B)),
    .binary .mul a.denominator b.denominator⟩

def sub (a b : FractionTemplate) : FractionTemplate := add a (negate b)

def mul (a b : FractionTemplate) : FractionTemplate :=
  ⟨.binary .xor a.negative b.negative, .binary .mul a.numerator b.numerator,
    .binary .mul a.denominator b.denominator⟩

def div (a b : FractionTemplate) : FractionTemplate :=
  select (.binary .eq b.numerator (.literalWord (.literal 0))) zero
    ⟨.binary .xor a.negative b.negative, .binary .mul a.numerator b.denominator,
      .binary .mul a.denominator b.numerator⟩

def leq (a b : FractionTemplate) : Template .bit :=
  let A := Template.binary .mul a.numerator b.denominator
  let B := Template.binary .mul b.numerator a.denominator
  .ite (.binary .beq a.negative b.negative)
    (.ite a.negative (.not (.binary .lt A B)) (.not (.binary .lt B A)))
    (.ite a.negative (.literalBit true)
      (.binary .and (.binary .eq A (.literalWord (.literal 0))) (.binary .eq B (.literalWord (.literal 0)))))

def less (a b : FractionTemplate) : Template .bit :=
  let A := Template.binary .mul a.numerator b.denominator
  let B := Template.binary .mul b.numerator a.denominator
  .ite (.binary .beq a.negative b.negative)
    (.ite a.negative (.binary .lt B A) (.binary .lt A B))
    (.ite a.negative
      (.not (.binary .and (.binary .eq A (.literalWord (.literal 0))) (.binary .eq B (.literalWord (.literal 0)))))
      (.literalBit false))

def equal (a b : FractionTemplate) : Template .bit := .binary .and (leq a b) (leq b a)
def maximum (a b : FractionTemplate) : FractionTemplate := select (leq a b) b a
def minimum (a b : FractionTemplate) : FractionTemplate := select (leq a b) a b

/-- Tags agree with UniformRationalProgramTable. Opcode 13 uses the actual
pointer-call result fanin in metadata field 1. Malformed tags return zero. -/
def instruction (opcode : ℕ) : FractionTemplate :=
  match opcode with
  | 0 => literal
  | 1 => atom 0
  | 2 => add (atom 0) (atom 1)
  | 3 => sub (atom 0) (atom 1)
  | 4 => mul (atom 0) (atom 1)
  | 5 => div (atom 0) (atom 1)
  | 6 => negate (atom 0)
  | 7 => maximum (atom 0) (atom 1)
  | 8 => minimum (atom 0) (atom 1)
  | 9 => ofBool (leq (atom 0) (atom 1))
  | 10 => ofBool (less (atom 0) (atom 1))
  | 11 => ofBool (equal (atom 0) (atom 1))
  | 12 => select (truth (atom 2)) (atom 0) (atom 1)
  | 13 => ofBool (.bitAtom (.literal 1))
  | _ => zero

def FractionTemplate.nodeCount (t : FractionTemplate) : ℕ :=
  t.negative.nodeCount + t.numerator.nodeCount + t.denominator.nodeCount

theorem instruction_nodeCount (opcode : ℕ) : (instruction opcode).nodeCount ≤ 1000 := by
  by_cases h : opcode < 14
  · interval_cases opcode
    all_goals simp [instruction, FractionTemplate.nodeCount, Template.nodeCount,
      literal, atom, add, sub, mul, div, negate, select, truth, leq, less, equal, maximum, minimum,
      ofBool, zero]
  · have hz : instruction opcode = zero := by
      rw [show opcode = opcode - 14 + 14 by omega]
      rfl
    rw [hz]
    simp [FractionTemplate.nodeCount, Template.nodeCount, zero]

end FairDivision.Optimization.UniformFractionTemplate
