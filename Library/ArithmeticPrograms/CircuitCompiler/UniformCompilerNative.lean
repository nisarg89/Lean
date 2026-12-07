import ArithmeticPrograms.CircuitCompiler.UniformCompilerTemplatePolytime

/-!
# Exact native interpretation of the uniform compiler templates

The word backend's correctness interface compares its literal emitted word
with the existing actual Std constructor. Its concrete implementation is
supplied by UniformBitblast. All other syntax and register encodings are
fully explicit here; no mathematical field evaluator occurs in this layer.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression
open UniformAIG UniformNatTable

variable {K U : ℕ}

def Template.nodeCount {s : «Sort»} : Template s → ℕ
  | .bitAtom _ | .wordAtom _ | .literalBit _ | .literalWord _ => 1
  | .not a => a.nodeCount + 1
  | .binary _ a b => a.nodeCount + b.nodeCount + 1
  | .ite c a b => c.nodeCount + a.nodeCount + b.nodeCount + 1

/-- Literal atom addresses are read from immutable metadata fields. -/
def Template.native {s : «Sort»} (e : Template s) (U : ℕ) (data : Word) : Expr U s :=
  match e with
  | .bitAtom a => .bit (.ofRaw (slot data (a.value data)))
  | .wordAtom a => .word (fun i => .ofRaw (slot data (a.value data + i.val)))
  | .literalBit b => .literal b
  | .literalWord n => .literal (BitVec.ofNat U (n.value data))
  | .not a => .not (a.native U data)
  | .binary op a b => .binary op (a.native U data) (b.native U data)
  | .ite c a b => .ite (c.native U data) (a.native U data) (b.native U data)

@[simp] theorem Template.native_size {s : «Sort»} (e : Template s) (U : ℕ) (data : Word) :
    (e.native U data).size = e.nodeCount := by
  induction e <;> simp_all [Template.native, Expr.size, Template.nodeCount]

/-- Exact value component of the source interpreter's result. -/
def registerCode (s : «Sort») (W : ℕ) : Register U s → Word :=
  match s with
  | .bit => fun r => List.replicate r.val true
  | .word => fun r => UniformVectorTable.encode W (UniformVectorTable.addresses r)

def runCode (s : «Sort») (W : ℕ) (result : Register U s × AIG (Fin K)) : Word :=
  pair (registerCode s W result.1) (UniformAIG.encode W result.2)

@[simp] theorem runCode_graph (s : «Sort») (W : ℕ)
    (result : Register U s × AIG (Fin K)) :
    resultGraph (runCode s W result) = UniformAIG.encode W result.2 := by
  simp [runCode, resultGraph]

@[simp] theorem runCode_bit (W : ℕ) (result : Wire × AIG (Fin K)) :
    resultWire (runCode (U := U) .bit W result) = result.1.val := by
  simp [runCode, registerCode, resultWire]

/-- Working room for any one actual arithmetic primitive. -/
def PrimitiveRoom (W : ℕ) (aig : AIG (Fin K)) (U : ℕ) : Prop :=
  K + U + 2 * (aig.decls.size + primitiveBudget U + 10) ≤ W

/-- Exact correctness obligations discharged by the actual encoded word
bit-blaster algorithms. All request/result formats are the shared concrete
finite tables, and all graph updates are the literal native constructors. -/
structure WordBackend.Correct (backend : WordBackend) : Prop where
  add : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWord aig a → validWord aig b →
    backend.add (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.add a b aig)
  sub : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWord aig a → validWord aig b →
    backend.sub (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.sub a b aig)
  mul : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWord aig a → validWord aig b →
    backend.mul (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.mul a b aig)
  equal : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWord aig a → validWord aig b →
    backend.equal (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.equal a b aig)
  less : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWord aig a → validWord aig b →
    backend.less (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.less a b aig)
  select : ∀ {K U : ℕ} (W : ℕ) (aig : AIG (Fin K)) (c : Wire) (a b : AIGRawBuilder.Word U),
    PrimitiveRoom W aig U → validWire aig c → validWord aig a → validWord aig b →
    backend.select (UniformVectorTable.request (UniformAIG.encode W aig) U c.val
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.wordConditional c a b aig)

end FairDivision.Optimization.UniformCompilerTemplate
