import ArithmeticPrograms.CircuitCompiler.UniformBitblastScalar
import Mathlib.Tactic

/-!
# Concrete finite vector and loop frames for encoded Std bit-blasting

Every vector stores literal raw complemented fanins. Appending a fanin and
retaining a loop source/counter/carry/graph are actual upstream FP word
operations. The protected iteration cap is one fixed polynomial in the
original input length; canonical size invariants remove truncation later.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblastFrames

open Complexity Complexity.Tactic.PolyTime UniformNatTable UniformAIG

abbrev Word := List Bool

/-- Append an address carried in unary to a literal vector table. -/
def pushPair (z : Word) : Word := UniformVectorTable.produce
  (fun z => width (pairFst z))
  (fun z => UniformVectorTable.length (pairFst z) + 1)
  (fun u => if (pairSnd u).length < UniformVectorTable.length (pairFst (pairFst u)) then
      UniformVectorTable.get (pairFst (pairFst u)) (pairSnd u).length
    else (pairSnd (pairFst u)).length) z

def push (v : Word) (r : ℕ) : Word := pushPair (pair v (List.replicate r true))

@[polytime] theorem pushPair_mem_FP : pushPair ∈ FP := by
  have hTable : (fun u => pairFst (pairFst u)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hSize := UniformVectorTable.length_unary.comp hTable
  have hOld : UnaryFn (fun u => UniformVectorTable.get (pairFst (pairFst u)) (pairSnd u).length) :=
    slot_computed_unary hTable ((UnaryFn.const 1).add UnaryFn.index)
  have hNew : UnaryFn (fun u => (pairSnd (pairFst u)).length) := UnaryFn.index.lift
  unfold pushPair
  exact UniformVectorTable.produce_mem_FP (width_unary.comp Cobham.fstBlock_mem_FP)
    ((UniformVectorTable.length_unary.comp Cobham.fstBlock_mem_FP).add (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.lt UnaryFn.index hSize) hOld hNew)

@[polytime] theorem push_mem_FP {v : Word → Word} {r : Word → ℕ}
    (hv : v ∈ FP) (hr : UnaryFn r) : (fun z => push (v z) (r z)) ∈ FP :=
  mem_FP_comp (mem_FP_pair hv hr.mem_FP) pushPair_mem_FP

@[polytime] theorem vectorGet_unary {v : Word → Word} {i : Word → ℕ}
    (hv : v ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => UniformVectorTable.get (v z) (i z)) :=
  slot_computed_unary hv ((UnaryFn.const 1).add hi)

@[polytime] theorem requestLeft_unary {q : Word → Word} {i : Word → ℕ}
    (hq : q ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => UniformVectorTable.left (q z) (i z)) :=
  slot_computed_unary (mem_FP_comp hq Cobham.sndBlock_mem_FP) ((UnaryFn.const 2).add hi)

@[polytime] theorem requestRight_unary {q : Word → Word} {i : Word → ℕ}
    (hq : q ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => UniformVectorTable.right (q z) (i z)) :=
  slot_computed_unary (mem_FP_comp hq Cobham.sndBlock_mem_FP)
    (((UnaryFn.const 2).add (UniformVectorTable.requestWidth_unary.comp hq)).add hi)

/-- Literal full loop state: immutable request, unary index, unary carry,
then the standard vector-result pair. -/
def pack (source : Word) (i carry : ℕ) (value : Word) : Word :=
  pair source (pair (List.replicate i true) (pair (List.replicate carry true) value))

def source (s : Word) : Word := pairFst s

def index (s : Word) : ℕ := (pairFst (pairSnd s)).length

def carry (s : Word) : ℕ := (pairFst (pairSnd (pairSnd s))).length

def value (s : Word) : Word := pairSnd (pairSnd (pairSnd s))

def vector (s : Word) : Word := pairFst (value s)

def graph (s : Word) : Word := pairSnd (value s)

@[polytime] theorem source_mem_FP : source ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem index_unary : UnaryFn index := by polytime [index]
@[polytime] theorem carry_unary : UnaryFn carry := by polytime [carry]
@[polytime] theorem value_mem_FP : value ∈ FP := by polytime [value]
@[polytime] theorem vector_mem_FP : vector ∈ FP := by polytime [vector]
@[polytime] theorem graph_mem_FP : graph ∈ FP := by polytime [graph]

@[polytime] theorem pack_mem_FP {s v : Word → Word} {i c : Word → ℕ}
    (hs : s ∈ FP) (hv : v ∈ FP) (hi : UnaryFn i) (hc : UnaryFn c) :
    (fun z => pack (s z) (i z) (c z) (v z)) ∈ FP :=
  mem_FP_pair hs (mem_FP_pair hi.mem_FP (mem_FP_pair hc.mem_FP hv))

@[simp] theorem source_pack (s v : Word) (i c : ℕ) : source (pack s i c v) = s := by simp [source, pack]
@[simp] theorem index_pack (s v : Word) (i c : ℕ) : index (pack s i c v) = i := by simp [index, pack]
@[simp] theorem carry_pack (s v : Word) (i c : ℕ) : carry (pack s i c v) = c := by simp [carry, pack]
@[simp] theorem value_pack (s v : Word) (i c : ℕ) : value (pack s i c v) = v := by simp [value, pack]
@[simp] theorem vector_pack (s v : Word) (i c : ℕ) : vector (pack s i c v) = pairFst v := by simp [vector]
@[simp] theorem graph_pack (s v : Word) (i c : ℕ) : graph (pack s i c v) = pairSnd v := by simp [graph]

/-- One literal protected-state bound for all primitive word algorithms. -/
def cap (z : Word) : ℕ := 1000 * (z.length + 1) ^ 4

@[polytime] theorem cap_unary : UnaryFn cap := by
  let size : Word → ℕ := fun z => z.length + 1
  have h : UnaryFn size := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have hCap : cap = fun z => 1000 * (size z * size z * size z * size z) := by
    funext z
    simp only [cap, size, pow_succ, pow_zero, one_mul]
  rw [hCap]
  exact (UnaryFn.const 1000).mul (((h.mul h).mul h).mul h)

/-- Exact encoded vector length, used by the canonical no-truncation invariant. -/
theorem vector_encoded_length (W : ℕ) (xs : List ℕ) :
    (UniformVectorTable.encode W xs).length = 2 * W + 2 + W * (xs.length + 1) := by
  simp [UniformVectorTable.encode, UniformNatTable.encode, pair_length,
    List.length_flatMap, UniformNatTable.field_length]
  ring

/-- Push is the literal canonical vector append whenever all fields fit. -/
theorem push_encode (W : ℕ) (xs : List ℕ) (r : ℕ)
    (hLength : xs.length + 1 ≤ W) (hEntries : ∀ x ∈ xs, x ≤ W) (hr : r ≤ W) :
    push (UniformVectorTable.encode W xs) r = UniformVectorTable.encode W (xs ++ [r]) := by
  have hHeader : UniformVectorTable.length (UniformVectorTable.encode W xs) = xs.length := by
    unfold UniformVectorTable.length UniformVectorTable.encode
    rw [UniformNatTable.slot_encode W (xs.length :: xs) 0 (by simp)]
    exact min_eq_left (show xs.length ≤ W by omega)
  have hGet : ∀ i < xs.length, UniformVectorTable.get (UniformVectorTable.encode W xs) i = xs.getD i 0 := by
    intro i hi
    have hEntry : xs.getD i 0 ≤ W := by
      apply hEntries
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    unfold UniformVectorTable.get UniformVectorTable.encode
    rw [UniformNatTable.slot_encode W (xs.length :: xs) (1 + i) (by simp; omega),
      Nat.add_comm 1 i, List.getD_cons_succ]
    exact min_eq_left hEntry
  have hWidth : width (UniformVectorTable.encode W xs) = W := by
    simp [UniformVectorTable.encode]
  rw [push, pushPair, UniformVectorTable.produce_eq]
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hWidth, hHeader]
  apply congrArg (UniformVectorTable.encode W)
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, pairFst_pair, pairSnd_pair, List.length_replicate]
    by_cases hOld : i < xs.length
    · simp [hOld, hGet i hOld, List.getD_eq_getElem xs 0 hOld, List.getElem_append]
    · have hi' : i < xs.length + 1 := by
        simpa only [List.length_map, List.length_range] using hi
      have hLast : i = xs.length := by omega
      subst i
      simp [List.getElem_append]

/-- A fully encoded loop state has a polynomial literal length. -/
theorem pack_length (s v : Word) (i c : ℕ) :
    (pack s i c v).length = 2 * s.length + 2 + 2 * i + 2 + 2 * c + 2 + v.length := by
  simp [pack, pair_length, Nat.add_assoc]

end FairDivision.Optimization.UniformBitblastFrames
