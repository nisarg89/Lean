import Mathlib.Data.List.GetD
import ArithmeticPrograms.CircuitCompiler.UniformBitblastLoops
import ArithmeticPrograms.CircuitCompiler.UniformCompilerLeafCorrectness
import Mathlib.Tactic

/-!
# Native states and exact invariants for the encoded zip/conditional loop

The native transition is exactly one Std cached BEq or if constructor.
Its continuation is the existing Std RefVec.zip.go or RefVec.ite.go.
Raw fanins and vector codes are invariant under graph-prefix casts. These
lemmas let the protected all-word loop be compared directly with the actual
native recursion, while retaining literal cache/declaration agreement.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBitblastMapNative

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastScalar UniformBitblastFrames UniformCompilerTemplate

abbrev Word := List Bool

variable {K U W : ℕ}

def vectorAddresses {K n : ℕ} {aig : AIG (Fin K)} (s : AIG.RefVec aig n) : List ℕ :=
  UniformVectorTable.addresses (writeWord s)

def vectorCode (W : ℕ) {K n : ℕ} {aig : AIG (Fin K)} (s : AIG.RefVec aig n) : Word :=
  UniformVectorTable.encode W (vectorAddresses s)

@[simp] theorem vectorAddresses_length {K n : ℕ} {aig : AIG (Fin K)} (s : AIG.RefVec aig n) :
    (vectorAddresses s).length = n := by simp [vectorAddresses]

@[simp] theorem vectorAddresses_cast {K n : ℕ} {a b : AIG (Fin K)} (s : AIG.RefVec a n) (h : a.decls.size ≤ b.decls.size) :
    vectorAddresses (s.cast h) = vectorAddresses s := rfl

@[simp] theorem vectorCode_cast {K n : ℕ} {a b : AIG (Fin K)} (s : AIG.RefVec a n) (h : a.decls.size ≤ b.decls.size) :
    vectorCode W (s.cast h) = vectorCode W s := rfl

@[simp] theorem writeRef_cast {K : ℕ} {a b : AIG (Fin K)} (r : AIG.Ref a) (h : a.decls.size ≤ b.decls.size) :
    writeRef (r.cast h) = writeRef r := rfl

@[simp] theorem vectorAddresses_get {K n : ℕ} {aig : AIG (Fin K)} (s : AIG.RefVec aig n) (i : Fin n) :
    (vectorAddresses s).getD i.val 0 = (writeRef (s.get i.val i.isLt)).val := by
  simp [vectorAddresses, UniformVectorTable.addresses, writeWord, AIG.RefVec.get, writeRef,
    List.getD_eq_getElem, i.isLt, fanin_value, fanin_mk_value]

@[simp] theorem vectorAddresses_push {K n : ℕ} {aig : AIG (Fin K)} (s : AIG.RefVec aig n) (r : AIG.Ref aig) :
    vectorAddresses (s.push r) = vectorAddresses s ++ [(writeRef r).val] := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < n + 1 := by simpa only [vectorAddresses_length] using hi
    have hGet : (vectorAddresses (s.push r))[i] = (writeRef ((s.push r).get i hi')).val :=
      (List.getD_eq_getElem _ _ hi).symm.trans (vectorAddresses_get (s.push r) ⟨i, hi'⟩)
    rw [hGet]
    by_cases hOld : i < n
    · have hs' : i < (vectorAddresses s).length := by simpa only [vectorAddresses_length] using hOld
      rw [AIG.RefVec.get_push_ref_lt s r i hOld, List.getElem_append_left hs']
      exact (vectorAddresses_get s ⟨i, hOld⟩).symm.trans (List.getD_eq_getElem _ _ hs')
    · have hLast : i = n := by simp at hi; omega
      have hTail : (vectorAddresses s).length ≤ i := by simp [hLast]
      rw [AIG.RefVec.get_push_ref_eq' s r i hLast, List.getElem_append_right hTail]
      simp [hLast]

/-- A genuine native prefix state, with all live refs automatically valid. -/
structure State (K U : ℕ) where
  aig : AIG (Fin K)
  curr : ℕ
  bounded : curr ≤ U
  discr : AIG.Ref aig
  lhs : AIG.RefVec aig U
  rhs : AIG.RefVec aig U
  acc : AIG.RefVec aig curr

/-- The one primitive called at the current native index. -/
def State.call (mode : Bool) (s : State K U) (h : s.curr < U) : AIG.Entrypoint (Fin K) :=
  if mode then s.aig.mkIfCached ⟨s.discr, s.lhs.get s.curr h, s.rhs.get s.curr h⟩
  else s.aig.mkBEqCached ⟨s.lhs.get s.curr h, s.rhs.get s.curr h⟩

theorem State.call_prefix (mode : Bool) (s : State K U) (h : s.curr < U) :
    AIG.IsPrefix s.aig.decls (s.call mode h).aig.decls := by
  cases mode
  · exact AIG.LawfulOperator.isPrefix_aig (f := AIG.mkBEqCached) _ _
  · exact AIG.LawfulOperator.isPrefix_aig (f := AIG.mkIfCached) _ _

theorem State.call_size (mode : Bool) (s : State K U) (h : s.curr < U) :
    (s.call mode h).aig.decls.size ≤ s.aig.decls.size + 3 := by
  cases mode
  · exact StdBitblastNodeBounds.mkBEq_size _ _
  · exact StdBitblastNodeBounds.mkIf_size _ _

def State.step (mode : Bool) (s : State K U) : State K U :=
  if h : s.curr < U then
    let next := s.call mode h
    let «prefix» := s.call_prefix mode h
    ⟨next.aig, s.curr + 1, by omega, s.discr.cast «prefix».size_le,
      s.lhs.cast «prefix».size_le, s.rhs.cast «prefix».size_le, (s.acc.cast «prefix».size_le).push next.ref⟩
  else s

/-- Literal request agreement, independent of any infeasible word state. -/
def Matches (q : Word) (s : State K U) : Prop :=
  UniformVectorTable.requestWidth q = U ∧
    UniformVectorTable.condition q = (writeRef s.discr).val ∧
    (∀ i : Fin U, UniformVectorTable.left q i.val = (writeRef (s.lhs.get i.val i.isLt)).val) ∧
    (∀ i : Fin U, UniformVectorTable.right q i.val = (writeRef (s.rhs.get i.val i.isLt)).val)

def State.code (q : Word) (W : ℕ) (s : State K U) : Word :=
  pack q s.curr 0 (pair (vectorCode W s.acc) (UniformAIG.encode W s.aig))

/-- Enough width for all remaining primitive calls, not a full quadratic
budget at every nested subcall. -/
def Room (W : ℕ) (s : State K U) : Prop :=
  K + U + 2 * (s.aig.decls.size + 3 * (U - s.curr) + 10) ≤ W

theorem step_matches (mode : Bool) (q : Word) (s : State K U) (hMatch : Matches q s) :
    Matches q (s.step mode) := by
  unfold State.step
  split
  · simpa only [Matches, AIG.RefVec.get_cast, writeRef_cast] using hMatch
  · exact hMatch

theorem step_room (mode : Bool) (s : State K U) (hRoom : Room W s) : Room W (s.step mode) := by
  unfold State.step
  split
  next h =>
    have hSize := s.call_size mode h
    have hDiff : U - s.curr = (U - (s.curr + 1)) + 1 := by omega
    dsimp [Room] at hRoom ⊢
    omega
  next h => exact hRoom

@[simp] theorem step_curr (mode : Bool) (s : State K U) :
    (s.step mode).curr = min U (s.curr + 1) := by
  by_cases h : s.curr < U
  · simp [State.step, h, Nat.min_eq_right (Nat.succ_le_of_lt h)]
  · have he : s.curr = U := s.bounded.antisymm (Nat.le_of_not_gt h)
    simp [State.step, he]

theorem iterate_curr (mode : Bool) (s : State K U) (n : ℕ) :
    ((State.step mode)^[n] s).curr = min U (s.curr + n) := by
  induction n with
  | zero => simp [s.bounded]
  | succ n ih =>
      rw [Function.iterate_succ_apply', step_curr, ih]
      omega

theorem iterate_room (mode : Bool) (s : State K U) (hRoom : Room W s) (n : ℕ) :
    Room W ((State.step mode)^[n] s) := by
  induction n with
  | zero => exact hRoom
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_room mode _ ih

theorem iterate_matches (mode : Bool) (q : Word) (s : State K U) (hMatch : Matches q s) (n : ℕ) :
    Matches q ((State.step mode)^[n] s) := by
  induction n with
  | zero => exact hMatch
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_matches mode q _ ih

/-- Exactly the existing native continuation, not a replacement circuit. -/
def State.finish (mode : Bool) (s : State K U) : AIG.RefVecEntry (Fin K) U :=
  if mode then AIG.RefVec.ite.go s.aig s.curr s.bounded s.discr s.lhs s.rhs s.acc
  else AIG.RefVec.zip.go s.aig s.curr s.acc s.bounded s.lhs s.rhs AIG.mkBEqCached

/-- One native transition preserves the literal Std continuation result. -/
theorem finish_step (mode : Bool) (s : State K U) : (s.step mode).finish mode = s.finish mode := by
  by_cases h : s.curr < U
  · let next := s.call mode h
    let grow := (s.call_prefix mode h).size_le
    let step : State K U :=
      ⟨next.aig, s.curr + 1, Nat.succ_le_of_lt h, s.discr.cast grow,
        s.lhs.cast grow, s.rhs.cast grow, (s.acc.cast grow).push next.ref⟩
    have hStep : s.step mode = step := by
      unfold State.step
      rw [dif_pos h]
    rw [hStep]
    cases mode
    · unfold State.finish
      simp only [Bool.false_eq_true, if_false]
      conv_rhs => rw [AIG.RefVec.zip.go, dif_pos h]
      rfl
    · unfold State.finish
      simp only [if_true]
      conv_rhs => rw [AIG.RefVec.ite.go, dif_pos h]
      rfl
  · simp [State.step, h]

theorem finish_iterate (mode : Bool) (s : State K U) (n : ℕ) :
    ((State.step mode)^[n] s).finish mode = s.finish mode := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', finish_step, ih]

/-- At the last index, the continuation is literally the saved vector/graph. -/
theorem finish_code_at_end (mode : Bool) (q : Word) (s : State K U) (hEnd : s.curr = U) :
    value (s.code q W) = runCode .word W (writeWord (s.finish mode).vec, (s.finish mode).aig) := by
  rcases s with ⟨aig, curr, hCurr, discr, lhs, rhs, acc⟩
  change curr = U at hEnd
  subst curr
  let s : State K U := ⟨aig, U, hCurr, discr, lhs, rhs, acc⟩
  have hFinish : s.finish mode = (⟨aig, acc⟩ : AIG.RefVecEntry (Fin K) U) := by
    cases mode
    · change AIG.RefVec.zip.go aig U acc hCurr lhs rhs AIG.mkBEqCached = _
      rw [AIG.RefVec.zip.go, dif_neg (Nat.lt_irrefl U)]
    · change AIG.RefVec.ite.go aig U hCurr discr lhs rhs acc = _
      rw [AIG.RefVec.ite.go, dif_neg (Nat.lt_irrefl U)]
  change value (s.code q W) = runCode .word W (writeWord (s.finish mode).vec, (s.finish mode).aig)
  rw [hFinish]
  simp [State.code, runCode, registerCode, vectorCode, vectorAddresses, s]

/-- Canonical states fit the original polynomial protective cap. The cap
is used only to totalize arbitrary words and disappears from native runs. -/
theorem code_length_le_cap (q : Word) (s : State K U) (hRoom : Room W s) (hW : W ≤ q.length) :
    (s.code q W).length ≤ cap q := by
  have hU : U ≤ W := by unfold Room at hRoom; omega
  have hSize : s.aig.decls.size ≤ W := by unfold Room at hRoom; omega
  have hCurr : s.curr ≤ W := s.bounded.trans hU
  have hW2 : W * W ≤ q.length * q.length := Nat.mul_le_mul hW hW
  have hN : 1 ≤ q.length + 1 := by omega
  have hN2 : 1 ≤ (q.length + 1) ^ 2 := Nat.one_le_pow 2 (q.length + 1) (by omega)
  have hPow := Nat.mul_le_mul_left ((q.length + 1) ^ 2) hN2
  simp only [State.code, pack_length, pair_length, vectorCode, vector_encoded_length,
    vectorAddresses_length, UniformAIG.encoded_length, cap]
  nlinarith

end FairDivision.Optimization.UniformBitblastMapNative
