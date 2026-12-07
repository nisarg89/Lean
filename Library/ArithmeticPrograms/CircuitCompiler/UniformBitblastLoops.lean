import ArithmeticPrograms.CircuitCompiler.UniformBitblastFrames
import Mathlib.Tactic

/-!
# Actual total FP source for the six Std word bit-blaster algorithms

These are literal finite-word algorithms, not truth-table evaluation. They
mirror Std's constructor order, two-pass equality, ripple carry, negation
followed by addition, countKnown operand swaps, and known-false multiplier
skips. Every loop uses the shared protected finite-word iterator, giving
actual machine FP on malformed words too. Native constructor agreement is
proved in the corresponding correctness modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.Optimization.UniformBitblast

open Complexity Complexity.Tactic.PolyTime UniformAIG UniformNatTable
open UniformBitblastScalar UniformBitblastFrames

abbrev Word := List Bool

local instance knownDecidable (g : Word) (r : ℕ) : Decidable (Known g r) :=
  inferInstanceAs (Decidable (UniformNatTable.slot g (1 + 4 * (r / 2)) = 0))

local instance isConstantDecidable (g : Word) (r : ℕ) (b : Bool) : Decidable (IsConstant g r b) :=
  inferInstanceAs (Decidable (Known g r ∧ r % 2 = if b then 1 else 0))

/-- Empty literal output vector paired with the request's current graph. -/
def emptyResult (z : Word) : Word := pair
  (UniformVectorTable.produce (fun z => width (pairFst z)) (fun _ => 0) (fun _ => 0) z) (pairFst z)

@[polytime] theorem emptyResult_mem_FP : emptyResult ∈ FP := by
  exact mem_FP_pair (UniformVectorTable.produce_mem_FP (width_unary.comp Cobham.fstBlock_mem_FP)
    (UnaryFn.const 0) (UnaryFn.const 0)) Cobham.fstBlock_mem_FP

/-- The same traversal handles literal per-coordinate if and per-coordinate
Boolean equality. It appends each actual scalar constructor result. -/
def mapStep (select : Bool) (s : Word) : Word :=
  if index s < UniformVectorTable.requestWidth (source s) then
    let next := if select then
      callIf (UniformBitblastFrames.graph s) (UniformVectorTable.condition (source s))
        (UniformVectorTable.left (source s) (index s)) (UniformVectorTable.right (source s) (index s))
      else callBEq (UniformBitblastFrames.graph s)
        (UniformVectorTable.left (source s) (index s)) (UniformVectorTable.right (source s) (index s))
    pack (source s) (index s + 1) 0
      (pair (push (vector s) (resultWire next)) (resultGraph next))
  else s

def mapInit (z : Word) : Word := pack z 0 0 (emptyResult z)

def mapVector (select : Bool) (z : Word) : Word :=
  value (UniformBoundedLoop.run (mapStep select) mapInit UniformVectorTable.requestWidth cap z)

@[polytime] theorem mapStep_mem_FP (select : Bool) : mapStep select ∈ FP := by
  cases select <;> polytime [mapStep]

@[polytime] theorem mapInit_mem_FP : mapInit ∈ FP := by polytime [mapInit]

@[polytime] theorem mapVector_mem_FP (select : Bool) : mapVector select ∈ FP :=
  mem_FP_comp (UniformBoundedLoop.run_mem_FP (mapStep_mem_FP select) mapInit_mem_FP
    UniformVectorTable.requestWidth_unary cap_unary) value_mem_FP

/-- Exact vector conditional algorithm. -/
def select : Word → Word := mapVector true
@[polytime] theorem select_mem_FP : select ∈ FP := mapVector_mem_FP true

/-- Equality folds the produced per-coordinate BEq vector only after all
BEq constructors have been called, matching Std's two passes exactly. -/
def foldCount (z : Word) : ℕ := UniformVectorTable.length (pairFst z)

def foldInit (z : Word) : Word := pack z 0 1 (pair (pairFst z) (pairSnd z))

def foldStep (s : Word) : Word :=
  if index s < UniformVectorTable.length (pairFst (source s)) then
    let next := callAnd (UniformBitblastFrames.graph s) (carry s)
      (UniformVectorTable.get (pairFst (source s)) (index s))
    pack (source s) (index s + 1) (resultWire next) (pair (vector s) (resultGraph next))
  else s

def foldFinish (s : Word) : Word := pair (List.replicate (carry s) true) (UniformBitblastFrames.graph s)

def foldAnd (z : Word) : Word :=
  foldFinish (UniformBoundedLoop.run foldStep foldInit foldCount cap z)

def equal (z : Word) : Word := foldAnd (mapVector false z)

@[polytime] theorem foldCount_unary : UnaryFn foldCount := by polytime [foldCount]
@[polytime] theorem foldInit_mem_FP : foldInit ∈ FP := by polytime [foldInit]
@[polytime] theorem foldStep_mem_FP : foldStep ∈ FP := by polytime [foldStep]
@[polytime] theorem foldFinish_mem_FP : foldFinish ∈ FP := by polytime [foldFinish]
@[polytime] theorem foldAnd_mem_FP : foldAnd ∈ FP :=
  mem_FP_comp (UniformBoundedLoop.run_mem_FP foldStep_mem_FP foldInit_mem_FP foldCount_unary cap_unary) foldFinish_mem_FP
@[polytime] theorem equal_mem_FP : equal ∈ FP := mem_FP_comp (mapVector_mem_FP false) foldAnd_mem_FP

/-- Count declarations that are literal false nodes, regardless of fanin
polarity; these are exactly Std.RefVec.countKnown's known input positions. -/
def countKnown (rightSide : Bool) (z : Word) : ℕ :=
  ∑ i ∈ Finset.range (UniformVectorTable.requestWidth z),
    if Known (pairFst z) (if rightSide then UniformVectorTable.right z i else UniformVectorTable.left z i) then 1 else 0

@[polytime] theorem countKnown_unary (rightSide : Bool) : UnaryFn (countKnown rightSide) := by
  have hTerm : UnaryFn (fun u : Word => if Known (pairFst (pairFst u))
      (if rightSide then UniformVectorTable.right (pairFst u) (pairSnd u).length
        else UniformVectorTable.left (pairFst u) (pairSnd u).length) then 1 else 0) := by
    cases rightSide <;> polytime
  refine (UniformVectorTable.requestWidth_unary.sum hTerm).of_eq ?_
  intro z
  simp only [countKnown, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Strict known-count comparison, including Std's swap on ties. -/
def orderedRequest (z : Word) : Word := UniformVectorTable.produceRequest pairFst
  UniformVectorTable.requestWidth (fun _ => 0)
  (fun u => if countKnown false (pairFst u) < countKnown true (pairFst u) then
      UniformVectorTable.left (pairFst u) (pairSnd u).length
    else UniformVectorTable.right (pairFst u) (pairSnd u).length)
  (fun u => if countKnown false (pairFst u) < countKnown true (pairFst u) then
      UniformVectorTable.right (pairFst u) (pairSnd u).length
    else UniformVectorTable.left (pairFst u) (pairSnd u).length) z

@[polytime] theorem orderedRequest_mem_FP : orderedRequest ∈ FP := by
  have hLeft := requestLeft_unary Cobham.fstBlock_mem_FP UnaryFn.index
  have hRight := requestRight_unary Cobham.fstBlock_mem_FP UnaryFn.index
  have hKeep := FPPred.lt (countKnown_unary false).lift (countKnown_unary true).lift
  unfold orderedRequest
  exact UniformVectorTable.produceRequest_mem_FP Cobham.fstBlock_mem_FP
    UniformVectorTable.requestWidth_unary (UnaryFn.const 0)
    (UnaryFn.ite hKeep hLeft hRight) (UnaryFn.ite hKeep hRight hLeft)

/-- Ripple-carry addition calls the exact full adder once per low-to-high
position and retains both literal output and carry addresses. -/
def addStep (s : Word) : Word :=
  if index s < UniformVectorTable.requestWidth (source s) then
    let next := fullAdder (tripleArguments (UniformBitblastFrames.graph s)
      (UniformVectorTable.left (source s) (index s)) (UniformVectorTable.right (source s) (index s)) (carry s))
    let out := slot (pairFst next) 0
    let nextCarry := slot (pairFst next) 1
    pack (source s) (index s + 1) nextCarry
      (pair (push (vector s) out) (pairSnd next))
  else s

def addInit (z : Word) : Word := mapInit (orderedRequest z)

def orderedWidth (z : Word) : ℕ := UniformVectorTable.requestWidth (orderedRequest z)

def add (z : Word) : Word :=
  value (UniformBoundedLoop.run addStep addInit orderedWidth cap z)

@[polytime] theorem addStep_mem_FP : addStep ∈ FP := by polytime [addStep]
@[polytime] theorem addInit_mem_FP : addInit ∈ FP := by polytime [addInit]
@[polytime] theorem orderedWidth_unary : UnaryFn orderedWidth := by polytime [orderedWidth]
@[polytime] theorem add_mem_FP : add ∈ FP :=
  mem_FP_comp (UniformBoundedLoop.run_mem_FP addStep_mem_FP addInit_mem_FP orderedWidth_unary cap_unary) value_mem_FP

/-- Carry-only subtraction comparison uses ~rhs and initial true carry,
then complements the final carry, exactly Std.BVPred.mkUlt. -/
def lessInit (z : Word) : Word := pack z 0 1 (emptyResult z)

def lessStep (s : Word) : Word :=
  if index s < UniformVectorTable.requestWidth (source s) then
    let next := fullAdderCarry (tripleArguments (UniformBitblastFrames.graph s)
      (UniformVectorTable.left (source s) (index s)) (flip (UniformVectorTable.right (source s) (index s))) (carry s))
    pack (source s) (index s + 1) (resultWire next) (pair (vector s) (resultGraph next))
  else s

def less (z : Word) : Word := complementedResult
  (foldFinish (UniformBoundedLoop.run lessStep lessInit UniformVectorTable.requestWidth cap z))

@[polytime] theorem lessInit_mem_FP : lessInit ∈ FP := by polytime [lessInit]
@[polytime] theorem lessStep_mem_FP : lessStep ∈ FP := by polytime [lessStep]
@[polytime] theorem less_mem_FP : less ∈ FP := by
  have hLoop := UniformBoundedLoop.run_mem_FP lessStep_mem_FP lessInit_mem_FP
    UniformVectorTable.requestWidth_unary cap_unary
  have hFinish := mem_FP_comp hLoop foldFinish_mem_FP
  exact mem_FP_of_eq (mem_FP_comp hFinish complementedResult_mem_FP) (fun _ => rfl)

/-- Literal ~rhs + 1 request, including the zero-width one vector. -/
def negRequest (z : Word) : Word := UniformVectorTable.produceRequest pairFst UniformVectorTable.requestWidth
  (fun _ => 0) (fun u => flip (UniformVectorTable.right (pairFst u) (pairSnd u).length))
  (fun u => if (pairSnd u).length = 0 then 1 else 0) z

def negResult : Word → Word := add ∘ negRequest

def subRequest : Word → Word := UniformVectorTable.produceRequest
  (pairSnd ∘ negResult) UniformVectorTable.requestWidth (fun _ => 0)
  (fun u => UniformVectorTable.left (pairFst u) (pairSnd u).length)
  (fun u => UniformVectorTable.get ((pairFst ∘ negResult ∘ pairFst) u) (pairSnd u).length)

def sub : Word → Word := add ∘ subRequest

@[polytime] theorem negRequest_mem_FP : negRequest ∈ FP := by
  unfold negRequest
  exact UniformVectorTable.produceRequest_mem_FP Cobham.fstBlock_mem_FP
    UniformVectorTable.requestWidth_unary (UnaryFn.const 0)
    (flip_unary (requestRight_unary Cobham.fstBlock_mem_FP UnaryFn.index))
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) (UnaryFn.const 1) (UnaryFn.const 0))

@[polytime] theorem negResult_mem_FP : negResult ∈ FP := by
  unfold negResult
  exact mem_FP_comp (f := negRequest) (g := add) negRequest_mem_FP add_mem_FP

@[polytime] theorem subRequest_mem_FP : subRequest ∈ FP := by
  have hGraph := mem_FP_comp (f := negResult) (g := pairSnd)
    negResult_mem_FP Cobham.sndBlock_mem_FP
  have hValue := mem_FP_comp (f := negResult ∘ pairFst) (g := pairFst)
    (mem_FP_comp (f := pairFst) (g := negResult) Cobham.fstBlock_mem_FP negResult_mem_FP)
    Cobham.fstBlock_mem_FP
  unfold subRequest
  exact UniformVectorTable.produceRequest_mem_FP hGraph UniformVectorTable.requestWidth_unary
    (UnaryFn.const 0) (requestLeft_unary Cobham.fstBlock_mem_FP UnaryFn.index)
    (vectorGet_unary hValue UnaryFn.index)

@[polytime] theorem sub_mem_FP : sub ∈ FP := by
  unfold sub
  exact mem_FP_comp (f := subRequest) (g := add) subRequest_mem_FP add_mem_FP

/-- The multiplier's first bit is an actual vector conditional against zero. -/
def mulFirstRequest (z : Word) : Word := UniformVectorTable.produceRequest pairFst UniformVectorTable.requestWidth
  (fun z => UniformVectorTable.right z 0)
  (fun u => UniformVectorTable.left (pairFst u) (pairSnd u).length) (fun _ => 0) z

def mulInit (z : Word) : Word :=
  let q := orderedRequest z
  if UniformVectorTable.requestWidth q = 0 then pack q 0 0 (emptyResult q)
  else pack q 1 0 (select (mulFirstRequest q))

/-- Literal constant left shift rewires addresses only; no graph call occurs. -/
def mulAddRequest (s : Word) : Word := UniformVectorTable.produceRequest UniformBitblastFrames.graph
  (fun s => UniformVectorTable.requestWidth (source s)) (fun _ => 0)
  (fun u => UniformVectorTable.get (vector (pairFst u)) (pairSnd u).length)
  (fun u => if (pairSnd u).length < index (pairFst u) then 0 else
    UniformVectorTable.left (source (pairFst u)) ((pairSnd u).length - index (pairFst u))) s

def mulAdded : Word → Word := add ∘ mulAddRequest

def mulSelectRequest : Word → Word := UniformVectorTable.produceRequest
  (pairSnd ∘ mulAdded) (fun s => UniformVectorTable.requestWidth (source s))
  (fun s => UniformVectorTable.right (source s) (index s))
  (fun u => UniformVectorTable.get ((pairFst ∘ mulAdded ∘ pairFst) u) (pairSnd u).length)
  (fun u => UniformVectorTable.get ((vector ∘ pairFst) u) (pairSnd u).length)

def mulStep (s : Word) : Word :=
  if index s < UniformVectorTable.requestWidth (source s) then
    if IsConstant (UniformBitblastFrames.graph s) (UniformVectorTable.right (source s) (index s)) false then
      pack (source s) (index s + 1) 0 (value s)
    else pack (source s) (index s + 1) 0 (select (mulSelectRequest s))
  else s

def mulRounds (z : Word) : ℕ := orderedWidth z - 1

def mul (z : Word) : Word := value (UniformBoundedLoop.run mulStep mulInit mulRounds cap z)

@[polytime] theorem mulFirstRequest_mem_FP : mulFirstRequest ∈ FP := by
  unfold mulFirstRequest
  exact UniformVectorTable.produceRequest_mem_FP Cobham.fstBlock_mem_FP
    UniformVectorTable.requestWidth_unary (UniformVectorTable.right_unary (UnaryFn.const 0))
    (requestLeft_unary Cobham.fstBlock_mem_FP UnaryFn.index) (UnaryFn.const 0)

@[polytime] theorem mulInit_mem_FP : mulInit ∈ FP := by polytime [mulInit]

@[polytime] theorem mulAddRequest_mem_FP : mulAddRequest ∈ FP := by
  have hWidth := UniformVectorTable.requestWidth_unary.comp source_mem_FP
  have hVector := mem_FP_comp Cobham.fstBlock_mem_FP vector_mem_FP
  have hSource := mem_FP_comp Cobham.fstBlock_mem_FP source_mem_FP
  have hShiftedIndex := UnaryFn.index.sub index_unary.lift
  have hRight := UnaryFn.ite (FPPred.lt UnaryFn.index index_unary.lift)
    (UnaryFn.const 0) (requestLeft_unary hSource hShiftedIndex)
  unfold mulAddRequest
  exact UniformVectorTable.produceRequest_mem_FP UniformBitblastFrames.graph_mem_FP
    hWidth (UnaryFn.const 0) (vectorGet_unary hVector UnaryFn.index) hRight

@[polytime] theorem mulAdded_mem_FP : mulAdded ∈ FP := by
  unfold mulAdded
  exact mem_FP_comp (f := mulAddRequest) (g := add) mulAddRequest_mem_FP add_mem_FP

@[polytime] theorem mulSelectRequest_mem_FP : mulSelectRequest ∈ FP := by
  have hWidth := UniformVectorTable.requestWidth_unary.comp source_mem_FP
  have hGraph := mem_FP_comp (f := mulAdded) (g := pairSnd)
    mulAdded_mem_FP Cobham.sndBlock_mem_FP
  have hLeft := mem_FP_comp (f := mulAdded ∘ pairFst) (g := pairFst)
    (mem_FP_comp (f := pairFst) (g := mulAdded) Cobham.fstBlock_mem_FP mulAdded_mem_FP)
    Cobham.fstBlock_mem_FP
  have hRight := mem_FP_comp Cobham.fstBlock_mem_FP vector_mem_FP
  unfold mulSelectRequest
  exact UniformVectorTable.produceRequest_mem_FP hGraph hWidth
    (requestRight_unary source_mem_FP index_unary)
    (vectorGet_unary hLeft UnaryFn.index) (vectorGet_unary hRight UnaryFn.index)

@[polytime] theorem mulStep_mem_FP : mulStep ∈ FP := by polytime [mulStep]
@[polytime] theorem mulRounds_unary : UnaryFn mulRounds := by polytime [mulRounds]
@[polytime] theorem mul_mem_FP : mul ∈ FP :=
  mem_FP_comp (UniformBoundedLoop.run_mem_FP mulStep_mem_FP mulInit_mem_FP mulRounds_unary cap_unary) value_mem_FP

/-- All six actual total word functions already carry machine FP proofs.
Their exact native constructor agreement is the separate Correct theorem. -/
def backend : UniformCompilerTemplate.WordBackend where
  add := add
  sub := sub
  mul := mul
  equal := equal
  less := less
  select := select
  add_efficient := add_mem_FP
  sub_efficient := sub_mem_FP
  mul_efficient := mul_mem_FP
  equal_efficient := equal_mem_FP
  less_efficient := less_mem_FP
  select_efficient := select_mem_FP

end FairDivision.Optimization.UniformBitblast
