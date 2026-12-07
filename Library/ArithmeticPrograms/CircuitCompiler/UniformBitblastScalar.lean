import ArithmeticPrograms.CircuitCompiler.UniformCompilerNative
import ArithmeticPrograms.CircuitCompiler.UniformAIGConditionalCorrectness
import Mathlib.Tactic

/-!
# Literal FP scalar calls used by the actual Std word algorithms

The full-adder helper follows Std's constructor/cache update order exactly:
two XORs for the output, then XOR/AND/AND/OR for carry. The repeated XOR is
intentional and is handled by the actual cache. Known-bit recognition reads
the original declaration kind, including duplicate false declarations; it
does not assume that every constant is node zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace FairDivision.Optimization.UniformBitblastScalar

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformAIG UniformNatTable

abbrev Word := List Bool

def tripleArguments (g : Word) (a b c : ℕ) : Word :=
  pair g (UniformNatTable.encode (width g) [a, b, c])

def callXor (g : Word) (a b : ℕ) : Word := mkXor (binaryArguments g a b)
def callBEq (g : Word) (a b : ℕ) : Word := mkBEq (binaryArguments g a b)
def callIf (g : Word) (c a b : ℕ) : Word := mkIf (tripleArguments g c a b)

@[polytime] theorem tripleArguments_mem_FP {g : Word → Word} {a b c : Word → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) (hc : UnaryFn c) :
    (fun z => tripleArguments (g z) (a z) (b z) (c z)) ∈ FP := by
  have hW := width_unary.comp hg
  have hA := field_mem_FP hW ha
  have hB := field_mem_FP hW hb
  have hC := field_mem_FP hW hc
  have hFields := Cobham.appendFn_mem_FP hA (Cobham.appendFn_mem_FP hB hC)
  simpa [tripleArguments, UniformNatTable.encode, List.flatMap_cons, List.append_assoc] using
    mem_FP_pair hg (mem_FP_pair hW.mem_FP hFields)

@[polytime] theorem callXor_mem_FP {g : Word → Word} {a b : Word → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => callXor (g z) (a z) (b z)) ∈ FP :=
  mem_FP_comp (binaryArguments_mem_FP hg ha hb) mkXor_mem_FP

@[polytime] theorem callBEq_mem_FP {g : Word → Word} {a b : Word → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => callBEq (g z) (a z) (b z)) ∈ FP :=
  mem_FP_comp (binaryArguments_mem_FP hg ha hb) mkBEq_mem_FP

@[polytime] theorem callIf_mem_FP {g : Word → Word} {c a b : Word → ℕ}
    (hg : g ∈ FP) (hc : UnaryFn c) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => callIf (g z) (c z) (a z) (b z)) ∈ FP :=
  mem_FP_comp (tripleArguments_mem_FP hg hc ha hb) mkIf_mem_FP

/-- Request order is lhs, rhs, incoming carry. -/
def fullAdderOut (z : Word) : Word :=
  let first := callXor (graph z) (left z) (right z)
  callXor (resultGraph first) (resultWire first) (third z)

def fullAdderCarry (z : Word) : Word :=
  let first := callXor (graph z) (left z) (right z)
  let second := callAnd (resultGraph first) (resultWire first) (third z)
  let thirdResult := callAnd (resultGraph second) (left z) (right z)
  callOr (resultGraph thirdResult) (resultWire second) (resultWire thirdResult)

/-- Two-register result [sum, outgoing carry], followed by the actual graph. -/
def fullAdder (z : Word) : Word :=
  let out := fullAdderOut z
  let carry := fullAdderCarry (tripleArguments (resultGraph out) (left z) (right z) (third z))
  pair (UniformNatTable.encode (width (resultGraph carry)) [resultWire out, resultWire carry]) (resultGraph carry)

@[polytime] theorem fullAdderOut_mem_FP : fullAdderOut ∈ FP := by polytime [fullAdderOut]
@[polytime] theorem fullAdderCarry_mem_FP : fullAdderCarry ∈ FP := by polytime [fullAdderCarry]
@[polytime] theorem fullAdder_mem_FP : fullAdder ∈ FP := by
  have hOut := fullAdderOut_mem_FP
  have hGraph : (fun z => resultGraph (fullAdderOut z)) ∈ FP :=
    mem_FP_comp hOut resultGraph_mem_FP
  have hArgs : (fun z => tripleArguments (resultGraph (fullAdderOut z))
      (left z) (right z) (third z)) ∈ FP :=
    tripleArguments_mem_FP hGraph left_unary right_unary third_unary
  have hCarry : (fun z => fullAdderCarry (tripleArguments (resultGraph (fullAdderOut z))
      (left z) (right z) (third z))) ∈ FP := mem_FP_comp hArgs fullAdderCarry_mem_FP
  have hWidth : UnaryFn (fun z => width (resultGraph (fullAdderCarry
      (tripleArguments (resultGraph (fullAdderOut z)) (left z) (right z) (third z))))) :=
    width_unary.comp (mem_FP_comp hCarry resultGraph_mem_FP)
  have hA := field_mem_FP hWidth (resultWire_unary.comp hOut)
  have hB := field_mem_FP hWidth (resultWire_unary.comp hCarry)
  refine mem_FP_of_eq (mem_FP_pair
    (mem_FP_pair hWidth.mem_FP (Cobham.appendFn_mem_FP hA hB))
    (mem_FP_comp hCarry resultGraph_mem_FP)) ?_
  intro z
  simp only [fullAdder, Function.comp_apply, UniformNatTable.encode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

variable {K W : ℕ}

@[simp] theorem tripleArguments_encode (aig : AIG (Fin K)) (a b c : ℕ) :
    tripleArguments (UniformAIG.encode W aig) a b c =
      pair (UniformAIG.encode W aig) (UniformNatTable.encode W [a, b, c]) := by
  simp [tripleArguments, UniformAIG.encode]

theorem callXor_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 5) ≤ W) :
    callXor (UniformAIG.encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W (aig.mkXorCached input) := by
  simpa [callXor, binaryArguments, binaryRequest, UniformAIG.encode] using mkXor_correct aig input hRoom

theorem callBEq_correct (aig : AIG (Fin K)) (input : AIG.BinaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 5) ≤ W) :
    callBEq (UniformAIG.encode W aig) (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W (aig.mkBEqCached input) := by
  simpa [callBEq, binaryArguments, binaryRequest, UniformAIG.encode] using mkBEq_correct aig input hRoom

theorem callIf_correct (aig : AIG (Fin K)) (input : AIG.TernaryInput aig)
    (hRoom : K + 2 * (aig.decls.size + 8) ≤ W) :
    callIf (UniformAIG.encode W aig) (writeRef input.discr).val (writeRef input.lhs).val (writeRef input.rhs).val =
      entryCode W (aig.mkIfCached input) := by
  simpa [callIf, tripleArguments, ternaryRequest, UniformAIG.encode] using mkIf_correct aig input hRoom

/-- Exact output half of Std's full adder, with the same cache updates. -/
theorem fullAdderOut_correct (aig : AIG (Fin K)) (input : FullAdderInput aig)
    (hRoom : K + 2 * (aig.decls.size + 12) ≤ W) :
    fullAdderOut (tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val) =
        entryCode W (mkFullAdderOut aig input) := by
  let first := aig.mkXorCached ⟨input.lhs, input.rhs⟩
  let hFirst := AIG.LawfulOperator.le_size (f := AIG.mkXorCached) aig ⟨input.lhs, input.rhs⟩
  have hSize := StdBitblastNodeBounds.mkXor_size aig ⟨input.lhs, input.rhs⟩
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  have hL : (writeRef input.lhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.lhs)
    omega
  have hR : (writeRef input.rhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.rhs)
    omega
  have hCin : (writeRef input.cin).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.cin)
    omega
  have hArgs := ternaryRequest_values aig ⟨input.lhs, input.rhs, input.cin⟩ hFits hL hR hCin
  have hRequest : tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val =
      ternaryRequest W aig (writeRef input.lhs) (writeRef input.rhs) (writeRef input.cin) :=
    tripleArguments_encode aig _ _ _
  have hA := callXor_correct (W := W) aig ⟨input.lhs, input.rhs⟩ (by omega)
  have hB := callXor_correct (W := W) first.aig ⟨first.ref, input.cin.cast hFirst⟩ (by dsimp [first] at *; omega)
  unfold fullAdderOut
  simp only [hRequest, hArgs.1, hArgs.2.1, hArgs.2.2.1, hArgs.2.2.2]
  rw [hA]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  simpa [first, mkFullAdderOut, AIG.Ref.cast, writeRef, fanin_mk_value] using hB

/-- Exact carry half; the scalar call order is XOR, AND, AND, OR. -/
theorem fullAdderCarry_correct (aig : AIG (Fin K)) (input : FullAdderInput aig)
    (hRoom : K + 2 * (aig.decls.size + 12) ≤ W) :
    fullAdderCarry (tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val) =
        entryCode W (mkFullAdderCarry aig input) := by
  let first := aig.mkXorCached ⟨input.lhs, input.rhs⟩
  let hFirst := AIG.LawfulOperator.le_size (f := AIG.mkXorCached) aig ⟨input.lhs, input.rhs⟩
  let second := first.aig.mkAndCached ⟨first.ref, input.cin.cast hFirst⟩
  let hSecond := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) first.aig ⟨first.ref, input.cin.cast hFirst⟩
  let thirdResult := second.aig.mkAndCached ⟨(input.lhs.cast hFirst).cast hSecond, (input.rhs.cast hFirst).cast hSecond⟩
  let hThird := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) second.aig
    ⟨(input.lhs.cast hFirst).cast hSecond, (input.rhs.cast hFirst).cast hSecond⟩
  have hSizeA := StdBitblastNodeBounds.mkXor_size aig ⟨input.lhs, input.rhs⟩
  have hSizeB := StdBitblastNodeBounds.mkAnd_size first.aig ⟨first.ref, input.cin.cast hFirst⟩
  have hSizeC := StdBitblastNodeBounds.mkAnd_size second.aig
    ⟨(input.lhs.cast hFirst).cast hSecond, (input.rhs.cast hFirst).cast hSecond⟩
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  have hL : (writeRef input.lhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.lhs)
    omega
  have hR : (writeRef input.rhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.rhs)
    omega
  have hCin : (writeRef input.cin).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.cin)
    omega
  have hArgs := ternaryRequest_values aig ⟨input.lhs, input.rhs, input.cin⟩ hFits hL hR hCin
  have hRequest : tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val =
      ternaryRequest W aig (writeRef input.lhs) (writeRef input.rhs) (writeRef input.cin) :=
    tripleArguments_encode aig _ _ _
  have hA := callXor_correct (W := W) aig ⟨input.lhs, input.rhs⟩ (by omega)
  have hB := callAnd_correct (W := W) first.aig ⟨first.ref, input.cin.cast hFirst⟩ (by omega) (by dsimp [first] at *; omega)
  have hC := callAnd_correct (W := W) second.aig ⟨(input.lhs.cast hFirst).cast hSecond, (input.rhs.cast hFirst).cast hSecond⟩
    (by omega) (by dsimp [first, second] at *; omega)
  have hD := callOr_correct (W := W) thirdResult.aig ⟨second.ref.cast hThird, thirdResult.ref⟩ (by
    dsimp [first, second, thirdResult] at *; omega)
  unfold fullAdderCarry
  simp only [hRequest, hArgs.1, hArgs.2.1, hArgs.2.2.1, hArgs.2.2.2]
  rw [hA]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [show callAnd (UniformAIG.encode W first.aig) (writeRef first.ref).val (writeRef input.cin).val = entryCode W second by
    simpa [AIG.Ref.cast, writeRef, fanin_mk_value, second] using hB]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [show callAnd (UniformAIG.encode W second.aig) (writeRef input.lhs).val (writeRef input.rhs).val = entryCode W thirdResult by
    simpa [AIG.Ref.cast, writeRef, fanin_mk_value, thirdResult] using hC]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  simpa [mkFullAdderCarry, first, second, thirdResult, AIG.Ref.cast, writeRef, fanin_mk_value] using hD

/-- Literal two-register encoding of the upstream full-adder result. -/
def fullAdderCode (W : ℕ) {K : ℕ} {aig : AIG (Fin K)} (out : FullAdderOutput aig) : Word :=
  pair (UniformNatTable.encode W [(writeRef out.out).val, (writeRef out.cout).val]) (UniformAIG.encode W out.aig)

theorem fullAdder_correct (aig : AIG (Fin K)) (input : FullAdderInput aig)
    (hRoom : K + 2 * (aig.decls.size + 24) ≤ W) :
    fullAdder (tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val) =
        fullAdderCode W (mkFullAdder aig input) := by
  let out := mkFullAdderOut aig input
  let hOut := AIG.LawfulOperator.le_size (f := mkFullAdderOut) aig input
  have hSize := StdBitblastNodeBounds.fullAdderOut_size aig input
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  have hL : (writeRef input.lhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.lhs)
    omega
  have hR : (writeRef input.rhs).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.rhs)
    omega
  have hCin : (writeRef input.cin).val ≤ W := by
    have := fanin_lt_twice_size aig _ (valid_write_ref input.cin)
    omega
  have hArgs := ternaryRequest_values aig ⟨input.lhs, input.rhs, input.cin⟩ hFits hL hR hCin
  have hRequest : tripleArguments (UniformAIG.encode W aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val =
      ternaryRequest W aig (writeRef input.lhs) (writeRef input.rhs) (writeRef input.cin) :=
    tripleArguments_encode aig _ _ _
  have hA := fullAdderOut_correct (W := W) aig input (by omega)
  have hB := fullAdderCarry_correct (W := W) out.aig (input.cast hOut) (by dsimp [out] at *; omega)
  rw [hRequest] at hA
  unfold fullAdder
  simp only [hRequest, hArgs.1, hArgs.2.1, hArgs.2.2.1, hArgs.2.2.2]
  rw [hA]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref]
  rw [show fullAdderCarry (tripleArguments (UniformAIG.encode W out.aig)
      (writeRef input.lhs).val (writeRef input.rhs).val (writeRef input.cin).val) =
      entryCode W (mkFullAdderCarry out.aig (input.cast hOut)) by
    simpa [FullAdderInput.cast, AIG.Ref.cast, writeRef, fanin_mk_value] using hB]
  simp only [resultGraph_entryCode, resultWire_entryCode_ref,
    UniformAIG.encode, UniformNatTable.width_encode]
  rfl

/-- Actual constant recognition reads declaration kind, not only node index. -/
def Known (g : Word) (r : ℕ) : Prop := slot g (1 + 4 * (r / 2)) = 0

def IsConstant (g : Word) (r : ℕ) (b : Bool) : Prop := Known g r ∧ r % 2 = if b then 1 else 0

@[polytime] theorem known_pred {g : Word → Word} {r : Word → ℕ}
    (hg : g ∈ FP) (hr : UnaryFn r) : FPPred (fun z => Known (g z) (r z)) := by polytime [Known]

@[polytime] theorem isConstant_pred {g : Word → Word} {r : Word → ℕ} (b : Bool)
    (hg : g ∈ FP) (hr : UnaryFn r) : FPPred (fun z => IsConstant (g z) (r z) b) := by polytime [IsConstant]

theorem known_correct (aig : AIG (Fin K)) (r : AIG.Ref aig) (hFits : Fits W aig) :
    Known (UniformAIG.encode W aig) (writeRef r).val ↔ aig.decls[r.gate]'r.hgate = .false := by
  have hRow := UniformAIG.slot_encode aig hFits (1 + 4 * r.gate) (by have h := r.hgate; omega)
  have hScalar : scalar aig (1 + 4 * r.gate) = kind (aig.decls[r.gate]'r.hgate) := by
    simpa using scalar_row aig ⟨r.gate, r.hgate⟩ 0
  have hGate : (writeRef r).val / 2 = r.gate := by
    change (writeRef r).gate = r.gate
    simp [writeRef]
  rw [Known, hGate, hRow, hScalar]
  cases hDecl : aig.decls[r.gate]'r.hgate <;> simp [UniformAIG.kind]

theorem isConstant_correct (aig : AIG (Fin K)) (r : AIG.Ref aig) (b : Bool) (hFits : Fits W aig) :
    IsConstant (UniformAIG.encode W aig) (writeRef r).val b ↔ aig.isConstant r b = true := by
  rw [IsConstant, known_correct aig r hFits]
  cases hDecl : aig.decls[r.gate]'r.hgate <;> cases hInvert : r.invert <;> cases b <;>
    simp [AIG.isConstant, hDecl, writeRef, fanin_mk_value, hInvert]

end FairDivision.Optimization.UniformBitblastScalar
