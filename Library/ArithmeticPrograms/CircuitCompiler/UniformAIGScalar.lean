import ArithmeticPrograms.CircuitCompiler.UniformAIGRead

/-!
# Actual finite-word implementations of Std's cached scalar constructors

The AND routine follows Std's exact order: sort by node address, query the
cache, simplify constant inputs, apply idempotency/contradiction, and append
only the remaining gate. Raw references retain the complemented low bit.
Every loop is an already certified finite table operation.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime UniformNatTable

/-- Three-field declaration request built from computed bounded fields. -/
def makeRequest (z : List Bool) (k a b : ℕ) : List Bool :=
  pair (graph z) (UniformNatTable.encode (width (graph z)) [k, a, b])

@[polytime] theorem makeRequest_mem_FP {k a b : List Bool → ℕ}
    (hk : UnaryFn k) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => makeRequest z (k z) (a z) (b z)) ∈ FP := by
  have hW := width_unary.comp graph_mem_FP
  have hf0 := field_mem_FP hW hk
  have hf1 := field_mem_FP hW ha
  have hf2 := field_mem_FP hW hb
  have hList := Cobham.appendFn_mem_FP hf0 (Cobham.appendFn_mem_FP hf1 hf2)
  have hKey := mem_FP_pair hW.mem_FP hList
  simpa [makeRequest, UniformNatTable.encode] using mem_FP_pair graph_mem_FP hKey

/-- Requests for ordinary scalar operators carry their input raw fanins. -/
def rawLeft (z : List Bool) : ℕ := slot (args z) 0
def rawRight (z : List Bool) : ℕ := slot (args z) 1

/-- The public raw builder loads an invalid address as literal false. -/
def loaded (z : List Bool) (r : ℕ) : ℕ := if r / 2 < nodeCount z then r else 0

def left (z : List Bool) : ℕ := loaded z (rawLeft z)
def right (z : List Bool) : ℕ := loaded z (rawRight z)

def sortedLeft (z : List Bool) : ℕ :=
  if left z / 2 < right z / 2 then left z else right z

def sortedRight (z : List Bool) : ℕ :=
  if left z / 2 < right z / 2 then right z else left z

def normalizedRequest (z : List Bool) : List Bool :=
  makeRequest z 2 (sortedLeft z) (sortedRight z)

/-- A constant node's value is its complemented low bit. -/
def IsFalse (z : List Bool) (r : ℕ) : Prop := rowKind z (r / 2) = 0 ∧ r % 2 = 0
def IsTrue (z : List Bool) (r : ℕ) : Prop := rowKind z (r / 2) = 0 ∧ r % 2 = 1

instance (z : List Bool) (r : ℕ) : Decidable (IsFalse z r) := by unfold IsFalse; infer_instance
instance (z : List Bool) (r : ℕ) : Decidable (IsTrue z r) := by unfold IsTrue; infer_instance

/-- The unsorted gate routine has precisely Std.mkGateCached.go's cases. -/
def andGo (z : List Bool) : List Bool :=
  let key := makeRequest z 2 (left z) (right z)
  if lookup key ≠ 0 then cachedNode key
  else if IsFalse z (left z) ∨ IsFalse z (right z) then returnWire z 0
  else if IsTrue z (left z) then returnWire z (right z)
  else if IsTrue z (right z) then returnWire z (left z)
  else if left z / 2 = right z / 2 then
    if left z % 2 = right z % 2 then returnWire z (left z)
    else returnWire z 0
  else cachedNode key

def swapArguments (z : List Bool) : List Bool :=
  pair (graph z) (UniformNatTable.encode (width (graph z)) [rawRight z, rawLeft z])

/-- Literal cached AND, including address sorting and cache-before-simplification. -/
def mkAnd (z : List Bool) : List Bool :=
  if left z / 2 < right z / 2 then andGo z else andGo (swapArguments z)

/-- Literal cached atom constructor. -/
def mkAtom (z : List Bool) : List Bool := cachedNode (makeRequest z 1 (rawLeft z) 0)

/-- Flipping the low reference bit is arithmetic on a bounded unary address. -/
def flip (r : ℕ) : ℕ := 2 * (r / 2) + (1 - r % 2)

def mkNot (z : List Bool) : List Bool := returnWire z (flip (left z))

@[polytime] theorem rawLeft_unary : UnaryFn rawLeft :=
  (slot_unary (UnaryFn.const 0)).comp args_mem_FP
@[polytime] theorem rawRight_unary : UnaryFn rawRight :=
  (slot_unary (UnaryFn.const 1)).comp args_mem_FP

@[polytime] theorem loaded_unary {r : List Bool → ℕ} (hr : UnaryFn r) :
    UnaryFn (fun z => loaded z (r z)) := by polytime [loaded]
@[polytime] theorem left_unary : UnaryFn left := loaded_unary rawLeft_unary
@[polytime] theorem right_unary : UnaryFn right := loaded_unary rawRight_unary
@[polytime] theorem sortedLeft_unary : UnaryFn sortedLeft := by polytime [sortedLeft]
@[polytime] theorem sortedRight_unary : UnaryFn sortedRight := by polytime [sortedRight]

@[polytime] theorem normalizedRequest_mem_FP : normalizedRequest ∈ FP :=
  makeRequest_mem_FP (UnaryFn.const 2) sortedLeft_unary sortedRight_unary

@[polytime] theorem isFalse_polytime {r : List Bool → ℕ} (hr : UnaryFn r) :
    FPPred (fun z => IsFalse z (r z)) := by
  exact (FPPred.eq (rowKind_unary (hr.div (UnaryFn.const 2))) (UnaryFn.const 0)).and
    (FPPred.eq (hr.mod (UnaryFn.const 2)) (UnaryFn.const 0))

@[polytime] theorem isTrue_polytime {r : List Bool → ℕ} (hr : UnaryFn r) :
    FPPred (fun z => IsTrue z (r z)) := by
  exact (FPPred.eq (rowKind_unary (hr.div (UnaryFn.const 2))) (UnaryFn.const 0)).and
    (FPPred.eq (hr.mod (UnaryFn.const 2)) (UnaryFn.const 1))

@[polytime] theorem andGo_mem_FP : andGo ∈ FP := by
  polytime [andGo]

@[polytime] theorem swapArguments_mem_FP : swapArguments ∈ FP := by
  have hW := width_unary.comp graph_mem_FP
  have hl := field_mem_FP hW rawRight_unary
  have hr := field_mem_FP hW rawLeft_unary
  have hArgs := mem_FP_pair hW.mem_FP (Cobham.appendFn_mem_FP hl hr)
  change (fun z => pair (graph z) (UniformNatTable.encode (width (graph z)) [rawRight z,rawLeft z])) ∈ FP
  simpa only [UniformNatTable.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    mem_FP_pair graph_mem_FP hArgs

@[polytime] theorem mkAnd_mem_FP : mkAnd ∈ FP := by
  polytime [mkAnd]

@[polytime] theorem mkAtom_mem_FP : mkAtom ∈ FP := by
  polytime [mkAtom]

@[polytime] theorem flip_unary {r : List Bool → ℕ} (hr : UnaryFn r) :
    UnaryFn (fun z => flip (r z)) := by polytime [flip]

@[polytime] theorem mkNot_mem_FP : mkNot ∈ FP := by
  polytime [mkNot]

end FairDivision.Optimization.UniformAIG
