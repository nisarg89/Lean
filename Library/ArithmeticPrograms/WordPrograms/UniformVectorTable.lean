import ArithmeticPrograms.CircuitCompiler.AIGRawBuilder
import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.UniformAIGRead
import ArithmeticPrograms.WordPrograms.UniformBoundedLoop

/-!
# Shared vector frames for the uniform Std bit-blaster source

A vector value is a natural table `[length] ++ rawFanins`. A word-operation
request pairs the current graph with a table
`[width, condition] ++ lhs ++ rhs`; the condition field is ignored by binary
operations. A word result pairs its vector table with the updated graph;
a predicate result uses the scalar result format from UniformAIG.

All readers and constructors are actual FP word functions. Literal vectors
retain raw complemented AIG addresses, not truth-table evaluations.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformVectorTable

open Complexity Complexity.Tactic.PolyTime UniformNatTable UniformAIG Std.Sat

abbrev Word := List Bool

def encode (W : ℕ) (xs : List ℕ) : Word := UniformNatTable.encode W (xs.length :: xs)
def length (z : Word) : ℕ := slot z 0
def get (z : Word) (i : ℕ) : ℕ := slot z (1 + i)

/-- Operation input, with two equally long literal address vectors. -/
def request (g : Word) (w condition : ℕ) (left right : List ℕ) : Word :=
  pair g (UniformNatTable.encode (UniformNatTable.width g) ([w, condition] ++ left ++ right))

def requestWidth (z : Word) : ℕ := slot (pairSnd z) 0
def condition (z : Word) : ℕ := slot (pairSnd z) 1
def left (z : Word) (i : ℕ) : ℕ := slot (pairSnd z) (2 + i)
def right (z : Word) (i : ℕ) : ℕ := slot (pairSnd z) (2 + requestWidth z + i)

def result (g : Word) (W : ℕ) (xs : List ℕ) : Word := pair (encode W xs) g

@[polytime] theorem length_unary : UnaryFn length := slot_unary (UnaryFn.const 0)
@[polytime] theorem get_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => get z (i z)) := slot_unary ((UnaryFn.const 1).add hi)

@[polytime] theorem requestWidth_unary : UnaryFn requestWidth :=
  (slot_unary (UnaryFn.const 0)).comp Cobham.sndBlock_mem_FP
@[polytime] theorem condition_unary : UnaryFn condition :=
  (slot_unary (UnaryFn.const 1)).comp Cobham.sndBlock_mem_FP

@[polytime] theorem left_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => left z (i z)) :=
  slot_computed_unary Cobham.sndBlock_mem_FP ((UnaryFn.const 2).add hi)

@[polytime] theorem right_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => right z (i z)) :=
  slot_computed_unary Cobham.sndBlock_mem_FP (((UnaryFn.const 2).add requestWidth_unary).add hi)

/-- Make a vector from a computed length and computed element rule. -/
def produce (W n value : Word → ℕ) (z : Word) : Word :=
  UniformNatTable.produce W (fun z => n z + 1)
    (fun u => if (pairSnd u).length = 0 then n (pairFst u)
      else value (pair (pairFst u) (List.replicate ((pairSnd u).length - 1) true))) z

@[polytime] theorem produce_mem_FP {W n value : Word → ℕ}
    (hW : UnaryFn W) (hn : UnaryFn n) (hv : UnaryFn value) : produce W n value ∈ FP := by
  apply UniformNatTable.produce_mem_FP hW (hn.add (UnaryFn.const 1))
  have hArg : (fun u => pair (pairFst u)
      (List.replicate ((pairSnd u).length - 1) true)) ∈ FP :=
    mem_FP_pair Cobham.fstBlock_mem_FP (UnaryFn.index.sub (UnaryFn.const 1)).mem_FP
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hn.lift (hv.comp hArg)

theorem produce_eq (W n value : Word → ℕ) (z : Word) :
    produce W n value z = encode (W z)
      ((List.range (n z)).map fun i => value (pair z (List.replicate i true))) := by
  rw [produce, UniformNatTable.produce_eq]
  unfold encode
  congr 1
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

/-- Construct a fixed operation request from literal computed coordinate rules. -/
def produceRequest (g : Word → Word) (w c l r : Word → ℕ) (z : Word) : Word :=
  pair (g z) (UniformNatTable.produce (fun z => UniformNatTable.width (g z))
    (fun z => 2 + 2 * w z)
    (fun u => let source := pairFst u; let i := (pairSnd u).length
      if i = 0 then w source else if i = 1 then c source
      else if i < 2 + w source then l (pair source (List.replicate (i - 2) true))
      else r (pair source (List.replicate (i - 2 - w source) true))) z)

@[polytime] theorem produceRequest_mem_FP {g : Word → Word} {w c l r : Word → ℕ}
    (hg : g ∈ FP) (hw : UnaryFn w) (hc : UnaryFn c)
    (hl : UnaryFn l) (hr : UnaryFn r) : produceRequest g w c l r ∈ FP := by
  have hRight : UnaryFn (fun z => r (pair (pairFst z)
      (List.replicate ((pairSnd z).length - 2 - w (pairFst z)) true))) :=
    hr.comp (mem_FP_pair Cobham.fstBlock_mem_FP
      (((UnaryFn.index.sub (UnaryFn.const 2)).sub hw.lift).mem_FP))
  have hRule : UnaryFn (fun u => let source := pairFst u; let i := (pairSnd u).length
      if i = 0 then w source else if i = 1 then c source
      else if i < 2 + w source then l (pair source (List.replicate (i - 2) true))
      else r (pair source (List.replicate (i - 2 - w source) true))) := by
    have hLeft := hl.comp (mem_FP_pair Cobham.fstBlock_mem_FP
      ((UnaryFn.index.sub (UnaryFn.const 2)).mem_FP))
    exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hw.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hc.lift
      (UnaryFn.ite (FPPred.lt UnaryFn.index ((UnaryFn.const 2).add hw.lift)) hLeft hRight))
  exact mem_FP_pair hg (UniformNatTable.produce_mem_FP (width_unary.comp hg)
    ((UnaryFn.const 2).add ((UnaryFn.const 2).mul hw)) hRule)

variable {K U W : ℕ}

/-- Literal vector register addresses in their existing little-endian order. -/
def addresses (r : AIGRawBuilder.Word U) : List ℕ := List.ofFn (fun i => (r i).val)

@[simp] theorem addresses_length (r : AIGRawBuilder.Word U) : (addresses r).length = U := by
  simp [addresses]

@[simp] theorem addresses_getD (r : AIGRawBuilder.Word U) (i : Fin U) :
    (addresses r).getD i.val 0 = (r i).val := by simp [addresses, List.getD_eq_getElem, i.isLt]

/-- Header/reference agreement for a canonical operation request. -/
theorem request_reads (aig : AIG (Fin K)) (hAig : UniformAIG.Fits W aig)
    (w condition : ℕ) (left right : List ℕ)
    (hl : left.length = w) (hr : right.length = w)
    (hw : w ≤ W) (hc : condition ≤ W)
    (hLeft : ∀ v ∈ left, v ≤ W) (hRight : ∀ v ∈ right, v ≤ W) :
    requestWidth (request (UniformAIG.encode W aig) w condition left right) = w ∧
    UniformVectorTable.condition (request (UniformAIG.encode W aig) w condition left right) = condition ∧
    (∀ i < w, UniformVectorTable.left (request (UniformAIG.encode W aig) w condition left right) i = left.getD i 0) ∧
    (∀ i < w, UniformVectorTable.right (request (UniformAIG.encode W aig) w condition left right) i = right.getD i 0) := by
  have hWidth : UniformNatTable.width (UniformAIG.encode W aig) = W := by
    simp [UniformAIG.encode]
  simp only [request, pairSnd_pair, hWidth, requestWidth, UniformVectorTable.condition,
    UniformVectorTable.left, UniformVectorTable.right]
  have hLength : ([w, condition] ++ left ++ right).length = 2 + 2 * w := by
    simp [hl, hr]
    omega
  have hFit : ∀ v ∈ [w, condition] ++ left ++ right, v ≤ W := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hv
    rcases hv with rfl | rfl | hv | hv
    · exact hw
    · exact hc
    · exact hLeft v hv
    · exact hRight v hv
  have hRead (i : ℕ) (hi : i < 2 + 2 * w) :
      UniformNatTable.slot (UniformNatTable.encode W ([w, condition] ++ left ++ right)) i =
        ([w, condition] ++ left ++ right).getD i 0 := by
    have hi' : i < ([w, condition] ++ left ++ right).length := by rw [hLength]; exact hi
    rw [UniformNatTable.slot_encode W _ i hi']
    apply min_eq_left
    apply hFit
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  have hHeader : UniformNatTable.slot
      (UniformNatTable.encode W ([w, condition] ++ left ++ right)) 0 = w := by
    simpa using hRead 0 (by omega)
  have hCondition : UniformNatTable.slot
      (UniformNatTable.encode W ([w, condition] ++ left ++ right)) 1 = condition := by
    simpa using hRead 1 (by omega)
  refine ⟨hHeader, hCondition, ?_, ?_⟩
  · intro i hi
    rw [hRead (2 + i) (by omega), List.append_assoc]
    rw [List.getD_append_right _ _ 0 _ (by simp <;> omega)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    exact List.getD_append left right 0 i (by simpa [hl] using hi)
  · intro i hi
    simp only [hHeader]
    rw [hRead (2 + w + i) (by omega), List.append_assoc]
    rw [List.getD_append_right _ _ 0 _ (by simp <;> omega)]
    simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [List.getD_append_right _ _ 0 _ (by rw [hl]; omega)]
    rw [hl, Nat.add_sub_cancel_left]

end FairDivision.Optimization.UniformVectorTable
