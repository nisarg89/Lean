import ArithmeticPrograms.WordPrograms.UniformVectorTable
import ArithmeticPrograms.CircuitCompiler.UniformAIGComposite
import ArithmeticPrograms.CircuitCompiler.AIGExpression

/-!
# Uniform source interpretation of fixed arithmetic macros

Templates are finite fixed syntax. Dynamic program size is handled by the
separate address-ordered instruction loop; this syntax never expands earlier
program cells. Every natural-valued template parameter carries its already
proved machine-based unary FP certificate.

A context pairs the current AIG table with immutable atom/metadata fields.
Subexpressions retain the same metadata and receive the actual graph produced
by the preceding subexpression. Results use the shared scalar/vector codecs.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Complexity.Tactic.PolyTime AIGExpression UniformAIG UniformNatTable

abbrev Word := List Bool

structure Number where
  value : Word → ℕ
  efficient : UnaryFn value

def Number.literal (n : ℕ) : Number := ⟨fun _ => n, UnaryFn.const n⟩
def Number.slot (i : Number) : Number :=
  ⟨fun z => UniformNatTable.slot z (i.value z), slot_unary i.efficient⟩
def Number.add (a b : Number) : Number := ⟨fun z => a.value z + b.value z, a.efficient.add b.efficient⟩
def Number.sub (a b : Number) : Number := ⟨fun z => a.value z - b.value z, a.efficient.sub b.efficient⟩
def Number.mul (a b : Number) : Number := ⟨fun z => a.value z * b.value z, a.efficient.mul b.efficient⟩
def Number.div (a b : Number) : Number := ⟨fun z => a.value z / b.value z, a.efficient.div b.efficient⟩
def Number.mod (a b : Number) : Number := ⟨fun z => a.value z % b.value z, a.efficient.mod b.efficient⟩

/-- Concrete word algorithms instantiate this interface; the template layer
requires their actual FP certificates, not an uncosted evaluation oracle. -/
structure WordBackend where
  add : Word → Word
  sub : Word → Word
  mul : Word → Word
  equal : Word → Word
  less : Word → Word
  select : Word → Word
  add_efficient : add ∈ FP
  sub_efficient : sub ∈ FP
  mul_efficient : mul ∈ FP
  equal_efficient : equal ∈ FP
  less_efficient : less ∈ FP
  select_efficient : select ∈ FP

inductive Template : «Sort» → Type where
  | bitAtom (address : Number) : Template .bit
  | wordAtom (start : Number) : Template .word
  | literalBit (b : Bool) : Template .bit
  | literalWord (n : Number) : Template .word
  | not (e : Template .bit) : Template .bit
  | binary {a b c : «Sort»} (op : Binary a b c) (left : Template a) (right : Template b) : Template c
  | ite {s : «Sort»} (condition : Template .bit) (left right : Template s) : Template s

/-- The metadata's first field is the arithmetic working width. -/
def wordWidth (data : Word) : ℕ := slot data 0

def continueWith (result context : Word) : Word := pair (resultGraph result) (pairSnd context)

@[polytime] theorem wordWidth_unary : UnaryFn wordWidth := slot_unary (UnaryFn.const 0)

@[polytime] theorem continueWith_mem_FP {result context : Word → Word}
    (hr : result ∈ FP) (hc : context ∈ FP) :
    (fun z => continueWith (result z) (context z)) ∈ FP :=
  mem_FP_pair (mem_FP_comp hr resultGraph_mem_FP) (mem_FP_comp hc Cobham.sndBlock_mem_FP)

/-- Return one literal raw fanin without altering the graph. -/
def bitResult (z : Word) (r : ℕ) : Word := pair (List.replicate r true) (pairFst z)

@[polytime] theorem bitResult_mem_FP {r : Word → ℕ} (hr : UnaryFn r) :
    (fun z => bitResult z (r z)) ∈ FP := mem_FP_pair hr.mem_FP Cobham.fstBlock_mem_FP

def atomWord (start : Number) (z : Word) : Word :=
  pair (UniformVectorTable.produce (fun z => width (pairFst z))
    (fun z => wordWidth (pairSnd z))
    (fun u => slot (pairSnd (pairFst u))
      (start.value (pairSnd (pairFst u)) + (pairSnd u).length)) z) (pairFst z)

@[polytime] theorem atomWord_mem_FP (start : Number) : atomWord start ∈ FP := by
  have hStart := start.efficient.comp Cobham.sndBlock_mem_FP
  have hRule : UnaryFn (fun u => slot (pairSnd (pairFst u))
      (start.value (pairSnd (pairFst u)) + (pairSnd u).length)) :=
    slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)
      (hStart.lift.add UnaryFn.index)
  exact mem_FP_pair (UniformVectorTable.produce_mem_FP
    (width_unary.comp Cobham.fstBlock_mem_FP)
    (wordWidth_unary.comp Cobham.sndBlock_mem_FP) hRule) Cobham.fstBlock_mem_FP

/-- Literal word bits are existing false/true fanins, not newly added gates. -/
def literalWord (n : Number) (z : Word) : Word :=
  let bits := Nat.toBitsLE (wordWidth (pairSnd z)) (n.value (pairSnd z))
  pair (UniformVectorTable.produce (fun z => width (pairFst z))
    (fun z => wordWidth (pairSnd z))
    (fun u => if (Nat.toBitsLE (wordWidth (pairSnd (pairFst u)))
      (n.value (pairSnd (pairFst u)))).getD (pairSnd u).length false then 1 else 0) z) (pairFst z)

@[polytime] theorem literalWord_mem_FP (n : Number) : literalWord n ∈ FP := by
  have hn := n.efficient.comp Cobham.sndBlock_mem_FP
  have hw := wordWidth_unary.comp Cobham.sndBlock_mem_FP
  have hBits := toBitsLE_mem_FP hw hn
  have hBit := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hBits) UnaryFn.index
  have hRule := UnaryFn.ite hBit (UnaryFn.const 1) (UnaryFn.const 0)
  exact mem_FP_pair (UniformVectorTable.produce_mem_FP
    (width_unary.comp Cobham.fstBlock_mem_FP) hw (by simpa using hRule)) Cobham.fstBlock_mem_FP

/-- Form a word request from two actual compiled child results. -/
def wordArguments (context left right : Word) (condition : ℕ := 0) : Word :=
  UniformVectorTable.produceRequest (fun _ => resultGraph right)
    (fun _ => wordWidth (pairSnd context)) (fun _ => condition)
    (fun u => UniformVectorTable.get (pairFst left) (pairSnd u).length)
    (fun u => UniformVectorTable.get (pairFst right) (pairSnd u).length) []

/-- Dependent-context version used by the FP source interpreter. -/
def wordArgumentsFn (context left right : Word → Word) (condition : Word → ℕ)
    (z : Word) : Word :=
  UniformVectorTable.produceRequest (fun z => resultGraph (right z))
    (fun z => wordWidth (pairSnd (context z))) condition
    (fun u => UniformVectorTable.get (pairFst (left (pairFst u))) (pairSnd u).length)
    (fun u => UniformVectorTable.get (pairFst (right (pairFst u))) (pairSnd u).length) z

set_option maxHeartbeats 700000 in
@[polytime] theorem wordArgumentsFn_mem_FP {context left right : Word → Word} {condition : Word → ℕ}
    (hc : context ∈ FP) (hl : left ∈ FP) (hr : right ∈ FP) (hd : UnaryFn condition) :
    wordArgumentsFn context left right condition ∈ FP := by
  have index : UnaryFn (fun u : Word => 1 + (pairSnd u).length) :=
    (UnaryFn.const 1).add UnaryFn.index
  have hLeft : (fun u => pairFst (left (pairFst u))) ∈ FP :=
    mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hl) Cobham.fstBlock_mem_FP
  have hRight : (fun u => pairFst (right (pairFst u))) ∈ FP :=
    mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hr) Cobham.fstBlock_mem_FP
  have hL : UnaryFn (fun u => UniformVectorTable.get (pairFst (left (pairFst u))) (pairSnd u).length) :=
    slot_computed_unary hLeft index
  have hR : UnaryFn (fun u => UniformVectorTable.get (pairFst (right (pairFst u))) (pairSnd u).length) :=
    slot_computed_unary hRight index
  have hGraph : (fun z => resultGraph (right z)) ∈ FP := mem_FP_comp hr resultGraph_mem_FP
  have hWidth : UnaryFn (fun z => wordWidth (pairSnd (context z))) :=
    wordWidth_unary.comp (mem_FP_comp hc Cobham.sndBlock_mem_FP)
  unfold wordArgumentsFn
  exact UniformVectorTable.produceRequest_mem_FP hGraph hWidth hd hL hR

/-- Actual child-to-operator wiring; Boolean operators use scalar requests. -/
def binaryCall (backend : WordBackend) {a b c : «Sort»} (op : Binary a b c)
    (context left right : Word) : Word :=
  match op with
  | .and => UniformAIG.callAnd (resultGraph right) (resultWire left) (resultWire right)
  | .or => UniformAIG.callOr (resultGraph right) (resultWire left) (resultWire right)
  | .xor => UniformAIG.mkXor (UniformAIG.binaryArguments (resultGraph right) (resultWire left) (resultWire right))
  | .beq => UniformAIG.mkBEq (UniformAIG.binaryArguments (resultGraph right) (resultWire left) (resultWire right))
  | .add => backend.add (wordArguments context left right)
  | .sub => backend.sub (wordArguments context left right)
  | .mul => backend.mul (wordArguments context left right)
  | .eq => backend.equal (wordArguments context left right)
  | .lt => backend.less (wordArguments context left right)

/-- Three actual scalar replies, with the final graph retained. -/
def scalarConditional (condition left right : Word) : Word :=
  UniformAIG.mkIf (pair (resultGraph right)
    (UniformNatTable.encode (width (resultGraph right))
      [resultWire condition, resultWire left, resultWire right]))

def selectCall (backend : WordBackend) (s : «Sort») (context condition left right : Word) : Word :=
  match s with
  | .bit => scalarConditional condition left right
  | .word => backend.select (wordArguments context left right (resultWire condition))

/-- Fixed-template recursion. Dynamic loops occur only in certified word
operators and fixed-record production. -/
def Template.compile (backend : WordBackend) {s : «Sort»} (e : Template s) (z : Word) : Word :=
  match e with
  | .bitAtom a => bitResult z (slot (pairSnd z) (a.value (pairSnd z)))
  | .wordAtom a => atomWord a z
  | .literalBit b => bitResult z b.toNat
  | .literalWord n => UniformCompilerTemplate.literalWord n z
  | .not e => complementedResult (e.compile backend z)
  | .binary op a b =>
      let left := a.compile backend z
      let right := b.compile backend (continueWith left z)
      binaryCall backend op z left right
  | .ite c a b =>
      let condition := c.compile backend z
      let left := a.compile backend (continueWith condition z)
      let right := b.compile backend (continueWith left z)
      selectCall backend s z condition left right

end FairDivision.Optimization.UniformCompilerTemplate
