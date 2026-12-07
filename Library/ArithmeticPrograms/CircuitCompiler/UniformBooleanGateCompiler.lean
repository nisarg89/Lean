import ArithmeticPrograms.Rational.UniformFractionNative
import ArithmeticPrograms.CircuitCompiler.UniformBooleanCircuitTable

/-!
# Actual finite source routines for one supplied Boolean gate

Metadata stores `[U,left,right]`, followed by the literal numerator fanins
for an input gate. Only an actual input gate compiles a fraction truth test.
Other gates use the cached scalar constructors through the fixed templates.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanGateCompiler

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder AIGExpression
open UniformCompilerTemplate UniformNatTable RationalAIGMacros FairDivision.FE

abbrev Word := List Bool

def inputTemplate : Template .bit :=
  .not (.binary .eq (.wordAtom (.literal 3)) (.literalWord (.literal 0)))
def constantTemplate : Template .bit := .bitAtom (.literal 1)
def negateTemplate : Template .bit := .not (.bitAtom (.literal 1))
def andTemplate : Template .bit := .binary .and (.bitAtom (.literal 1)) (.bitAtom (.literal 2))
def orTemplate : Template .bit := .binary .or (.bitAtom (.literal 1)) (.bitAtom (.literal 2))
def xorTemplate : Template .bit := .binary .xor (.bitAtom (.literal 1)) (.bitAtom (.literal 2))

def template (tag : ℕ) : Template .bit :=
  match tag with
  | 0 => inputTemplate
  | 1 => constantTemplate
  | 2 => negateTemplate
  | 3 => andTemplate
  | 4 => orTemplate
  | 5 => xorTemplate
  | _ => .literalBit false

def compile (backend : WordBackend) (tag : Word → ℕ) (z : Word) : Word :=
  if tag z = 0 then inputTemplate.compile backend z
  else if tag z = 1 then constantTemplate.compile backend z
  else if tag z = 2 then negateTemplate.compile backend z
  else if tag z = 3 then andTemplate.compile backend z
  else if tag z = 4 then orTemplate.compile backend z
  else if tag z = 5 then xorTemplate.compile backend z
  else (Template.literalBit false).compile backend z

theorem compile_mem_FP (backend : WordBackend) {tag : Word → ℕ} (ht : UnaryFn tag) :
    compile backend tag ∈ FP := by
  unfold compile
  exact (FPPred.eq ht (UnaryFn.const 0)).ite_mem_FP (inputTemplate.compile_mem_FP backend)
    ((FPPred.eq ht (UnaryFn.const 1)).ite_mem_FP (constantTemplate.compile_mem_FP backend)
    ((FPPred.eq ht (UnaryFn.const 2)).ite_mem_FP (negateTemplate.compile_mem_FP backend)
    ((FPPred.eq ht (UnaryFn.const 3)).ite_mem_FP (andTemplate.compile_mem_FP backend)
    ((FPPred.eq ht (UnaryFn.const 4)).ite_mem_FP (orTemplate.compile_mem_FP backend)
    ((FPPred.eq ht (UnaryFn.const 5)).ite_mem_FP (xorTemplate.compile_mem_FP backend)
      ((Template.literalBit false).compile_mem_FP backend))))))

theorem compile_eq (backend : WordBackend) (tag : Word → ℕ) (z : Word) :
    compile backend tag z = (template (tag z)).compile backend z := by
  by_cases h : tag z < 6
  · have : tag z = 0 ∨ tag z = 1 ∨ tag z = 2 ∨ tag z = 3 ∨ tag z = 4 ∨ tag z = 5 := by omega
    rcases this with h | h | h | h | h | h <;> simp [compile, template, h]
  · have hNone : ∀ i < 6, tag z ≠ i := by omega
    have hz : template (tag z) = .literalBit false := by
      rw [show tag z = tag z - 6 + 6 by omega]; rfl
    simp [compile, hNone, hz]

theorem template_size (tag : ℕ) : (template tag).nodeCount ≤ 5 := by
  by_cases h : tag < 6
  · interval_cases tag <;> simp [template, inputTemplate, constantTemplate,
      negateTemplate, andTemplate, orTemplate, xorTemplate, Template.nodeCount]
  · rw [show tag = tag - 6 + 6 by omega]
    simp [template, Template.nodeCount]

variable {K U W : ℕ}

/-- Direct exact agreement for every literal gate, with all input metadata
read equations stated explicitly for the later address-loop induction. -/
theorem native_gate_compile {inputs gates : ℕ} (gate : BoolGate inputs gates)
    (input : Fin inputs → FractionRegister U) (cells : Fin gates → Wire)
    (data : Word) (hU : wordWidth data = U)
    (hLeft : slot data 1 = match gate with
      | .input _ => 0 | .constant b => b.toNat | .negate i => (cells i).val
      | .conj i _ | .disj i _ | .exclusiveOr i _ => (cells i).val)
    (hRight : slot data 2 = (fun op : BoolGate inputs gates => match op with
      | .conj _ j | .disj _ j | .exclusiveOr _ j => (cells j).val | _ => 0) gate)
    (hInput : ∀ (j : Fin inputs), gate = .input j → ∀ i : Fin U,
      slot data (3 + i.val) = ((input j).numerator i).val)
    (aig : AIG (Fin K)) :
    ((template ((UniformBooleanCircuitTable.gateFields gate).getD 0 0)).native U data).compile aig =
      (RationalAIGBooleanCall.gateExpr input cells gate).compile aig := by
  cases gate with
  | input j =>
      have hVec : (fun i : Fin U => AIG.Fanin.ofRaw (slot data (3 + i.val))) =
          (input j).numerator := by
        funext i; rw [hInput j rfl i] <;> simp
      simp [UniformBooleanCircuitTable.gateFields, template, inputTemplate,
        Template.native, Number.literal, hVec, RationalAIGBooleanCall.gateExpr,
        FractionExpr.truth, FractionExpr.atom]
  | constant b =>
      simpa [UniformBooleanCircuitTable.gateFields, template, constantTemplate,
        Template.native, Number.literal, hLeft, RationalAIGBooleanCall.gateExpr] using
        UniformFractionTemplate.compile_constant_address (U := U) b aig
  | negate i | conj i j | disj i j | exclusiveOr i j =>
      simp [UniformBooleanCircuitTable.gateFields, template, negateTemplate,
        andTemplate, orTemplate, xorTemplate, Template.native, Number.literal,
        hLeft, hRight, RationalAIGBooleanCall.gateExpr]

end FairDivision.Optimization.UniformBooleanGateCompiler
