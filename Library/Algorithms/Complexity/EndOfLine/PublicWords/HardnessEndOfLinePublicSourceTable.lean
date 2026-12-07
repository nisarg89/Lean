import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceReaders
import ArithmeticPrograms.WordPrograms.UniformNatTable
import Mathlib.Tactic

/-!
# A literal FP canonical EOL word to finite natural table producer

Each public scalar output receives a fixed block of three nodes per source
word position plus one output node. Primary inputs are shared; address zero
is a false constant. Raw negation flags become explicit negate/copy nodes,
then the raw AND/OR gate. Malformed scalar codes select a false output.
The fixed stride avoids prefix-sum or variable-length gate-table searches.
The resulting table has exactly the UniformInput header/source/output/gate
layout. Typed semantic agreement is proved in the normalization module.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceTable

open Complexity Complexity.Tactic.PolyTime
open FairDivision.Optimization
open GameTheory.Complexity.Backend
open PublicSourceReaders

abbrev Word := List Bool

def bits (input : Word) : ℕ := endOfLineWidth input

def stride (input : Word) : ℕ := 3 * input.length + 1

def gateCount (input : Word) : ℕ := 1 + bits input + bits input * stride input

def blockBase (input : Word) (output : ℕ) : ℕ := 1 + bits input + output * stride input

def outputAddress (input : Word) (output : ℕ) : ℕ := blockBase input output + 3 * input.length

/-- Valid raw references are relocated to input gates or prior triple ends;
invalid references are sanitized to the initial false node. -/
def referenceAddress (input : Word) (output row reference : ℕ) : ℕ :=
  if reference < bits input then 1 + reference
  else if reference < bits input + row then blockBase input output + 3 * (reference - bits input) + 2
  else 0

def localOffset (input : Word) (gate : ℕ) : ℕ := (gate - (1 + bits input)) % stride input

def outputIndex (input : Word) (gate : ℕ) : ℕ := (gate - (1 + bits input)) / stride input

def scalarContext (input : Word) (successor : Bool) (gate : ℕ) : Word :=
  PublicSourceReaders.context input successor (outputIndex input gate)

def gateContext (input : Word) (successor : Bool) (gate : ℕ) : Word :=
  pair (scalarContext input successor gate) (List.replicate (localOffset input gate / 3) true)

/-- Exact public-to-internal opcode conversion. There is no unit-cost call
to a source circuit evaluator in this writer. -/
def rowTag (input : Word) (successor : Bool) (gate : ℕ) : ℕ :=
  if gate = 0 then 1
  else if gate ≤ bits input then 0
  else if localOffset input gate = 3 * input.length then
    if ValidScalar (scalarContext input successor gate) then 3 else 1
  else if localOffset input gate / 3 < PublicSourceReaders.count (scalarContext input successor gate) then
    if localOffset input gate % 3 = 0 then (if negated₀ (gateContext input successor gate) then 2 else 3)
    else if localOffset input gate % 3 = 1 then (if negated₁ (gateContext input successor gate) then 2 else 3)
    else if operation (gateContext input successor gate) then 3 else 4
  else 1

def rowLeft (input : Word) (successor : Bool) (gate : ℕ) : ℕ :=
  if gate = 0 then 0
  else if gate ≤ bits input then gate - 1
  else if localOffset input gate = 3 * input.length then
    if ValidScalar (scalarContext input successor gate) then
      blockBase input (outputIndex input gate) + 3 * (PublicSourceReaders.count (scalarContext input successor gate) - 1) + 2
    else 0
  else if localOffset input gate / 3 < PublicSourceReaders.count (scalarContext input successor gate) then
    if localOffset input gate % 3 = 2 then
      blockBase input (outputIndex input gate) + 3 * (localOffset input gate / 3)
    else referenceAddress input (outputIndex input gate) (localOffset input gate / 3)
      (if localOffset input gate % 3 = 0 then reference₀ (gateContext input successor gate)
        else reference₁ (gateContext input successor gate))
  else 0

def rowRight (input : Word) (successor : Bool) (gate : ℕ) : ℕ :=
  if rowTag input successor gate = 3 ∨ rowTag input successor gate = 4 then
    if gate > bits input ∧ localOffset input gate < 3 * input.length ∧ localOffset input gate % 3 = 2 then
      blockBase input (outputIndex input gate) + 3 * (localOffset input gate / 3) + 1
    else rowLeft input successor gate
  else 0

def rowField (input : Word) (successor : Bool) (gate component : ℕ) : ℕ :=
  if component = 0 then rowTag input successor gate
  else if component = 1 then rowLeft input successor gate
  else if component = 2 then rowRight input successor gate else 0

/-- The exact agreed field layout, including the zero source word. -/
def fieldCount (input : Word) : ℕ := 3 + 3 * bits input + 6 * gateCount input

def width (input : Word) : ℕ := bits input + 2 * gateCount input + 10000

/-- One actual numeric field at the unary index in the second component. -/
def value (z : Word) : ℕ :=
  let input := pairFst z
  let i := (pairSnd z).length
  let N := bits input
  let G := gateCount input
  if i = 0 then N
  else if i = 1 ∨ i = 2 then G
  else if i < 3 + N then 0
  else if i < 3 + 2 * N then outputAddress input (i - (3 + N))
  else if i < 3 + 3 * N then outputAddress input (i - (3 + 2 * N))
  else if i < 3 + 3 * N + 3 * G then
    rowField input true ((i - (3 + 3 * N)) / 3) ((i - (3 + 3 * N)) % 3)
  else rowField input false ((i - (3 + 3 * N + 3 * G)) / 3) ((i - (3 + 3 * N + 3 * G)) % 3)

/-- The total Boolean source adapter, including every malformed public word. -/
def encode (input : Word) : Word := UniformNatTable.produce width fieldCount value input

@[polytime] theorem bits_unary : UnaryFn bits := by polytime [bits, endOfLineWidth]
@[polytime] theorem stride_unary : UnaryFn stride := by polytime [stride]
@[polytime] theorem gateCount_unary : UnaryFn gateCount := by polytime [gateCount]
@[polytime] theorem fieldCount_unary : UnaryFn fieldCount := by polytime [fieldCount]
@[polytime] theorem width_unary : UnaryFn width := by polytime [width]

/-- Building scalar contexts preserves actual FP and unary index witnesses. -/
@[polytime] theorem context_mem_FP {source : Word → Word} {side : Word → Bool} {i : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hi : UnaryFn i) :
    (fun z => PublicSourceReaders.context (source z) (side z) (i z)) ∈ FP := by
  have hFlag : (fun z => [side z]) ∈ FP :=
    mem_FP_of_eq hSide.flag_mem_FP (fun z => by cases side z <;> rfl)
  exact mem_FP_pair hs (mem_FP_pair hFlag hi.mem_FP)

@[polytime] theorem localOffset_unary {source : Word → Word} {g : Word → ℕ}
    (hs : source ∈ FP) (hg : UnaryFn g) : UnaryFn (fun z => localOffset (source z) (g z)) := by
  polytime [localOffset]

@[polytime] theorem outputIndex_unary {source : Word → Word} {g : Word → ℕ}
    (hs : source ∈ FP) (hg : UnaryFn g) : UnaryFn (fun z => outputIndex (source z) (g z)) := by
  polytime [outputIndex]

@[polytime] theorem blockBase_unary {source : Word → Word} {i : Word → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => blockBase (source z) (i z)) := by
  polytime [blockBase]

@[polytime] theorem outputAddress_unary {source : Word → Word} {i : Word → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => outputAddress (source z) (i z)) := by
  polytime [outputAddress]

@[polytime] theorem referenceAddress_unary {source : Word → Word} {i row r : Word → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn i) (hrow : UnaryFn row) (hr : UnaryFn r) :
    UnaryFn (fun z => referenceAddress (source z) (i z) (row z) (r z)) := by
  polytime [referenceAddress]

@[polytime] theorem scalarContext_mem_FP {source : Word → Word} {side : Word → Bool} {g : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) :
    (fun z => scalarContext (source z) (side z) (g z)) ∈ FP := by
  polytime [scalarContext]

@[polytime] theorem gateContext_mem_FP {source : Word → Word} {side : Word → Bool} {g : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) :
    (fun z => gateContext (source z) (side z) (g z)) ∈ FP := by
  polytime [gateContext]

@[polytime] theorem rowTag_unary {source : Word → Word} {side : Word → Bool} {g : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) :
    UnaryFn (fun z => rowTag (source z) (side z) (g z)) := by
  have hBits := bits_unary.comp hs
  have hScalar := scalarContext_mem_FP hs hSide hg
  have hGate := gateContext_mem_FP hs hSide hg
  have hValid := validScalar_pred.comp hScalar
  have hCount := count_unary.comp hScalar
  have hNegated₀ := negated₀_pred.comp hGate
  have hNegated₁ := negated₁_pred.comp hGate
  have hOperation := operation_pred.comp hGate
  polytime [rowTag]

@[polytime] theorem rowLeft_unary {source : Word → Word} {side : Word → Bool} {g : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) :
    UnaryFn (fun z => rowLeft (source z) (side z) (g z)) := by
  polytime [rowLeft]

@[polytime] theorem rowRight_unary {source : Word → Word} {side : Word → Bool} {g : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) :
    UnaryFn (fun z => rowRight (source z) (side z) (g z)) := by
  polytime [rowRight]

@[polytime] theorem rowField_unary {source : Word → Word} {side : Word → Bool} {g k : Word → ℕ}
    (hs : source ∈ FP) (hSide : FPPred (fun z => side z = true)) (hg : UnaryFn g) (hk : UnaryFn k) :
    UnaryFn (fun z => rowField (source z) (side z) (g z) (k z)) := by
  polytime [rowField]

@[polytime] theorem value_unary : UnaryFn value := by
  have hIndex := UnaryFn.index
  have hN := bits_unary.comp pairFst_mem_FP
  have hG := gateCount_unary.comp pairFst_mem_FP
  have hSourceEnd := (UnaryFn.const 3).add hN
  have hSuccessorEnd := (UnaryFn.const 3).add ((UnaryFn.const 2).mul hN)
  have hPredecessorEnd := (UnaryFn.const 3).add ((UnaryFn.const 3).mul hN)
  have hGateEnd := hPredecessorEnd.add ((UnaryFn.const 3).mul hG)
  have hSuccessorOutput := outputAddress_unary pairFst_mem_FP (hIndex.sub hSourceEnd)
  have hPredecessorOutput := outputAddress_unary pairFst_mem_FP (hIndex.sub hSuccessorEnd)
  have hSuccessorRow := rowField_unary pairFst_mem_FP (FPPred.const (true = true))
    ((hIndex.sub hPredecessorEnd).div (UnaryFn.const 3))
    ((hIndex.sub hPredecessorEnd).mod (UnaryFn.const 3))
  have hPredecessorRow := rowField_unary pairFst_mem_FP (FPPred.const (false = true))
    ((hIndex.sub hGateEnd).div (UnaryFn.const 3))
    ((hIndex.sub hGateEnd).mod (UnaryFn.const 3))
  unfold value
  exact UnaryFn.ite (FPPred.eq hIndex (UnaryFn.const 0)) hN
    (UnaryFn.ite ((FPPred.eq hIndex (UnaryFn.const 1)).or
      (FPPred.eq hIndex (UnaryFn.const 2))) hG
      (UnaryFn.ite (FPPred.lt hIndex hSourceEnd) (UnaryFn.const 0)
        (UnaryFn.ite (FPPred.lt hIndex hSuccessorEnd) hSuccessorOutput
          (UnaryFn.ite (FPPred.lt hIndex hPredecessorEnd) hPredecessorOutput
            (UnaryFn.ite (FPPred.lt hIndex hGateEnd) hSuccessorRow hPredecessorRow)))))

/-- The actual total source-table writer belongs to upstream machine FP. -/
theorem encode_mem_FP : encode ∈ FP :=
  UniformNatTable.produce_mem_FP width_unary fieldCount_unary value_unary

theorem encode_eq (input : Word) : encode input = UniformNatTable.encode (width input)
    ((List.range (fieldCount input)).map fun i => value (pair input (List.replicate i true))) :=
  UniformNatTable.produce_eq width fieldCount value input

/-- The padding budget and two circuit tables are explicit fixed polynomials. -/
theorem gateCount_polynomial_bound (input : Word) : gateCount input ≤ 3 * input.length ^ 2 + 2 * input.length + 1 := by
  have hN : endOfLineWidth input ≤ input.length := pairFst_length_le input
  have hMul := Nat.mul_le_mul_right (3 * input.length + 1) hN
  dsimp [gateCount, stride, bits]
  nlinarith

theorem gateCount_positive (input : Word) : 0 < gateCount input := by unfold gateCount; omega

theorem stride_positive (input : Word) : 0 < stride input := by unfold stride; omega

end PublicSourceTable
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
