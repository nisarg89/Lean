import GameTheoryComplexity.Backend.EndOfLineSemantics
import Complexitylib.Tactic.PolyTime
import GameTheoryComplexity.Backend.CircuitCodeValidation
import Mathlib.Tactic

/-!
# Actual FP readers for the canonical GameTheory EOL source codec

The public source is the exact upstream width-ruler/pair-of-circuit-vectors
word. Vector entries are positive-family-tagged raw AND/OR circuits, with
terminated unary references and independent negation bits. This module
reuses the upstream prefix/rest/syntax machines, and supplies only the
indexed shrinking scans and numeric projections needed by the internal
finite table writer. All malformed words have literal total reader values.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceReaders

open Complexity Complexity.Tactic.PolyTime
open GameTheory.Complexity.Backend
open Complexity.CircuitCode

abbrev Word := List Bool

/-- A shrinking suffix scanner, with unary position carried in the second
component. This is an ordinary total word algorithm. -/
def indexedSuffix (step : Word → Word) (z : Word) : Word :=
  step^[(pairSnd z).length] (pairFst z)

theorem indexedSuffix_length_le (step : Word → Word) (hShrink : ∀ z, (step z).length ≤ z.length)
    (z : Word) (n : ℕ) : (step^[n] z).length ≤ z.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hShrink _).trans ih

theorem indexedSuffix_mem_FP (step : Word → Word) (hs : step ∈ FP)
    (hShrink : ∀ z, (step z).length ≤ z.length) : indexedSuffix step ∈ FP := by
  exact Cobham.iterate_mem_FP hs pairFst_mem_FP pairSnd_mem_FP pairFst_mem_FP
    (fun z n _ => indexedSuffix_length_le step hShrink (pairFst z) n)

theorem gateRest_length_le (z : Word) : (circuitGateRest z).length ≤ z.length := by
  simp only [circuitGateRest, circuitUnaryRest, List.length_drop]
  omega

/-- Reuse the exact literal unary-field skipping machine twice. -/
@[polytime] theorem gateRest_mem_FP : circuitGateRest ∈ FP := by
  have hDrop : (fun z : Word => z.drop 3) ∈ FP :=
    drop_mem_FP id_mem_FP (UnaryFn.const 3)
  exact mem_FP_of_eq
    (mem_FP_comp (mem_FP_comp hDrop circuitUnaryRest_mem_FP) circuitUnaryRest_mem_FP)
    (fun _ => rfl)

@[polytime] theorem unaryPrefix_mem_FP : circuitUnaryPrefix ∈ FP := circuitUnaryPrefix_mem_FP
@[polytime] theorem unaryRest_mem_FP : circuitUnaryRest ∈ FP := circuitUnaryRest_mem_FP
@[polytime] theorem syntaxFlag_mem_FP : circuitCodeSyntaxFlag ∈ FP := circuitCodeSyntaxFlag_mem_FP

/-- Upstream circuit vector indexing as an actual uniform FP routine. -/
def vectorCode (z : Word) : Word := pairFst (indexedSuffix pairSnd z)

@[polytime] theorem vectorCode_mem_FP : vectorCode ∈ FP :=
  mem_FP_comp (indexedSuffix_mem_FP pairSnd pairSnd_mem_FP pairSnd_length_le) pairFst_mem_FP

@[simp] theorem vectorCode_pair (codes : Word) (i : ℕ) :
    vectorCode (pair codes (List.replicate i true)) = circuitVectorCodeAt codes i := by
  simp [vectorCode, indexedSuffix, circuitVectorCodeAt]

/-- Scalar context: public source, then direction bit and unary output index.
A true direction chooses successor, false chooses predecessor. -/
def context (input : Word) (successor : Bool) (output : ℕ) : Word :=
  pair input (pair [successor] (List.replicate output true))

def input (z : Word) : Word := pairFst z

def direction (z : Word) : Bool := (pairFst (pairSnd z)).getD 0 false

def outputIndex (z : Word) : ℕ := (pairSnd (pairSnd z)).length

def bits (z : Word) : ℕ := endOfLineWidth (input z)

def vector (z : Word) : Word :=
  if direction z then pairSnd (pairSnd (input z)) else pairFst (pairSnd (input z))

def scalarCode (z : Word) : Word := vectorCode (pair (vector z) (List.replicate (outputIndex z) true))

def rawCode (z : Word) : Word := (scalarCode z).tail

def count (z : Word) : ℕ := (circuitUnaryPrefix (rawCode z)).length

def rawBody (z : Word) : Word := circuitUnaryRest (rawCode z)

@[simp] theorem scalarCode_context (source : Word) (side : Bool) (i : ℕ) :
    scalarCode (context source side i) = circuitVectorCodeAt
      (if side then pairSnd (pairSnd source) else pairFst (pairSnd source)) i := by
  simp [scalarCode, context, vector, direction, input, outputIndex]

@[polytime] theorem bits_unary : UnaryFn bits := by polytime [bits, input, endOfLineWidth]
@[polytime] theorem outputIndex_unary : UnaryFn outputIndex := by polytime [outputIndex]
@[polytime] theorem direction_pred : FPPred (fun z => direction z = true) := by polytime [direction]
@[polytime] theorem input_mem_FP : input ∈ FP := pairFst_mem_FP
@[polytime] theorem vector_mem_FP : vector ∈ FP := by polytime [vector]
@[polytime] theorem scalarCode_mem_FP : scalarCode ∈ FP := by
  exact mem_FP_of_eq
    (mem_FP_comp (Cobham.pairFn_mem_FP vector_mem_FP outputIndex_unary.mem_FP)
      vectorCode_mem_FP) (fun _ => rfl)
@[polytime] theorem rawCode_mem_FP : rawCode ∈ FP := by polytime [rawCode]
@[polytime] theorem count_unary : UnaryFn count := by polytime [count]
@[polytime] theorem rawBody_mem_FP : rawBody ∈ FP := by polytime [rawBody]

/-- Gate context pairs a scalar context with its unary gate index. -/
def gateStream (z : Word) : Word :=
  indexedSuffix circuitGateRest (pair (rawBody (pairFst z)) (pairSnd z))

def reference₀ (z : Word) : ℕ := (circuitUnaryPrefix ((gateStream z).drop 3)).length

def reference₁ (z : Word) : ℕ :=
  (circuitUnaryPrefix (circuitUnaryRest ((gateStream z).drop 3))).length

def operation (z : Word) : Bool := (gateStream z).getD 0 false

def negated₀ (z : Word) : Bool := (gateStream z).getD 1 false

def negated₁ (z : Word) : Bool := (gateStream z).getD 2 false

@[polytime] theorem gateStream_mem_FP : gateStream ∈ FP := by
  have hScan := indexedSuffix_mem_FP circuitGateRest gateRest_mem_FP gateRest_length_le
  polytime [gateStream]

@[polytime] theorem reference₀_unary : UnaryFn reference₀ := by polytime [reference₀]
@[polytime] theorem reference₁_unary : UnaryFn reference₁ := by polytime [reference₁]
@[polytime] theorem operation_pred : FPPred (fun z => operation z = true) := by polytime [operation]
@[polytime] theorem negated₀_pred : FPPred (fun z => negated₀ z = true) := by polytime [negated₀]
@[polytime] theorem negated₁_pred : FPPred (fun z => negated₁ z = true) := by polytime [negated₁]

/-- The total count of forward/out-of-range references in the declared gates. -/
def badReferences (z : Word) : ℕ :=
  ∑ j ∈ Finset.range (count z),
    if reference₀ (pair z (List.replicate j true)) < bits z + j ∧
      reference₁ (pair z (List.replicate j true)) < bits z + j then 0 else 1

@[polytime] theorem badReferences_unary : UnaryFn badReferences := by
  have hBound : UnaryFn (fun u : Word => bits (pairFst u) + (pairSnd u).length) :=
    bits_unary.lift.add UnaryFn.index
  have hGood : FPPred (fun u : Word =>
      reference₀ u < bits (pairFst u) + (pairSnd u).length ∧
        reference₁ u < bits (pairFst u) + (pairSnd u).length) :=
    (FPPred.lt reference₀_unary hBound).and (FPPred.lt reference₁_unary hBound)
  have hTerm : UnaryFn (fun u : Word =>
      if reference₀ u < bits (pairFst u) + (pairSnd u).length ∧
        reference₁ u < bits (pairFst u) + (pairSnd u).length then 0 else 1) :=
    UnaryFn.ite hGood (UnaryFn.const 0) (UnaryFn.const 1)
  apply (count_unary.sum hTerm).of_eq
  intro z
  simp only [badReferences, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Every rejected scalar code denotes the upstream default false bit.
This test includes the family tag, exact syntax, nonempty gate count, and
all topological reference inequalities. -/
def ValidScalar (z : Word) : Prop :=
  0 < bits z ∧ (scalarCode z).getD 0 false = true ∧
    circuitCodeSyntaxFlag (rawCode z) = [true] ∧ 0 < count z ∧ badReferences z = 0

instance (z : Word) : Decidable (ValidScalar z) := by
  unfold ValidScalar
  infer_instance

@[polytime] theorem validScalar_pred : FPPred ValidScalar := by
  have hSyntaxBit := FPPred.getBit
    (mem_FP_comp rawCode_mem_FP syntaxFlag_mem_FP) (UnaryFn.const 0)
  have hSyntax : FPPred (fun z : Word => circuitCodeSyntaxFlag (rawCode z) = [true]) := by
    apply hSyntaxBit.of_iff
    intro z
    rcases circuitCodeSyntaxFlag_flag (rawCode z) with hTrue | hFalse
    · simp [Function.comp_def, hTrue]
    · simp [Function.comp_def, hFalse]
  apply ((FPPred.lt (UnaryFn.const 0) bits_unary).and
    ((FPPred.getBit scalarCode_mem_FP (UnaryFn.const 0)).and
      (hSyntax.and ((FPPred.lt (UnaryFn.const 0) count_unary).and
        (FPPred.eq badReferences_unary (UnaryFn.const 0)))))).of_iff
  intro z
  simp only [ValidScalar, List.getD_eq_getElem?_getD]

/-- Literal skip agreement on a canonical gate prefix. -/
theorem gateRest_encode (gate : RawGate) (rest : Word) :
    circuitGateRest (gate.encode ++ rest) = rest := by
  simp [circuitGateRest, RawGate.encode, circuitUnaryRest_encode, List.append_assoc]

/-- The indexed parser is exactly the canonical raw-list suffix, including
indices past the last gate, which yield an empty stream. -/
theorem gateRest_iterate_encode (raw : RawCircuit) (i : ℕ) :
    circuitGateRest^[i] (raw.flatMap RawGate.encode) = (raw.drop i).flatMap RawGate.encode := by
  induction i generalizing raw with
  | zero => rfl
  | succ i ih =>
      cases raw with
      | nil =>
          change circuitGateRest^[i + 1] [] = []
          exact Function.iterate_fixed (by rfl : circuitGateRest [] = []) (i + 1)
      | cons gate raw =>
          rw [Function.iterate_succ_apply]
          simpa [gateRest_encode, List.flatMap_cons] using ih raw

/-- Numeric and Boolean field readers agree exactly with each raw gate. -/
theorem gate_fields_encode (gate : RawGate) (rest : Word) :
    (circuitUnaryPrefix ((gate.encode ++ rest).drop 3)).length = gate.input₀ ∧
    (circuitUnaryPrefix (circuitUnaryRest ((gate.encode ++ rest).drop 3))).length = gate.input₁ ∧
    (gate.encode ++ rest).getD 0 false = gate.opBit ∧
    (gate.encode ++ rest).getD 1 false = gate.negated₀ ∧
    (gate.encode ++ rest).getD 2 false = gate.negated₁ := by
  simp [RawGate.encode, List.append_assoc, circuitUnaryPrefix_encode, circuitUnaryRest_encode]

/-- All declared references are valid exactly when the bad count vanishes. -/
theorem badReferences_eq_zero_iff (z : Word) : badReferences z = 0 ↔
    ∀ j < count z,
      reference₀ (pair z (List.replicate j true)) < bits z + j ∧
      reference₁ (pair z (List.replicate j true)) < bits z + j := by
  rw [badReferences, Finset.sum_eq_zero_iff_of_nonneg (by intro j hj; positivity)]
  simp only [Finset.mem_range]
  constructor
  · intro h j hj
    have hTerm := h j hj
    by_contra hBad
    simp [hBad] at hTerm
  · intro h j hj
    rw [if_pos (h j hj)]

end PublicSourceReaders
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
