import ArithmeticPrograms.CircuitCompiler.UniformBitblastMapCorrectness
import Mathlib.Tactic

/-!
# Exact native AND fold and two-pass word equality

The encoded equality algorithm first constructs every BEq bit, then folds
AND from the native true reference. The native fold continuation and its
actual cache/declaration sequence are preserved step by step. Empty words
return the existing true reference without a graph update.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.Optimization.UniformBitblastEquality

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative
open UniformBitblastMapCorrectness UniformCompilerTemplate

abbrev Word := List Bool
variable {K U W : ℕ}

structure State (K U : ℕ) where
  aig : AIG (Fin K)
  curr : ℕ
  bounded : curr ≤ U
  acc : AIG.Ref aig
  input : AIG.RefVec aig U

def State.step (s : State K U) : State K U :=
  if h : s.curr < U then
    let next := s.aig.mkAndCached ⟨s.acc, s.input.get s.curr h⟩
    let «prefix» := AIG.LawfulOperator.le_size (f := AIG.mkAndCached) s.aig ⟨s.acc, s.input.get s.curr h⟩
    ⟨next.aig, s.curr + 1, by omega, next.ref, s.input.cast «prefix»⟩
  else s

def Matches (q : Word) (s : State K U) : Prop :=
  UniformVectorTable.length (pairFst q) = U ∧
    ∀ i : Fin U, UniformVectorTable.get (pairFst q) i.val = (writeRef (s.input.get i.val i.isLt)).val

def State.code (q : Word) (W : ℕ) (s : State K U) : Word :=
  pack q s.curr (writeRef s.acc).val (pair (vectorCode W s.input) (UniformAIG.encode W s.aig))

def Room (W : ℕ) (s : State K U) : Prop :=
  K + U + 2 * (s.aig.decls.size + (U - s.curr) + 4) ≤ W

/-- The existing native fold.go is the continuation of this literal state. -/
def State.finish (s : State K U) : AIG.Entrypoint (Fin K) :=
  AIG.RefVec.fold.go s.aig s.acc s.curr U s.input AIG.mkAndCached

theorem step_matches (q : Word) (s : State K U) (h : Matches q s) : Matches q s.step := by
  unfold State.step
  split <;> simpa [Matches, AIG.RefVec.get, AIG.RefVec.cast, AIG.RefVec.cast', writeRef] using h

theorem step_room (s : State K U) (hRoom : Room W s) : Room W s.step := by
  unfold State.step
  split
  next h =>
    have hSize := StdBitblastNodeBounds.mkAnd_size s.aig ⟨s.acc, s.input.get s.curr h⟩
    have hDiff : U - s.curr = (U - (s.curr + 1)) + 1 := by omega
    dsimp [Room] at hRoom ⊢
    omega
  next h => exact hRoom

@[simp] theorem step_curr (s : State K U) : s.step.curr = min U (s.curr + 1) := by
  by_cases h : s.curr < U
  · simp only [State.step, dif_pos h, min_eq_right (Nat.succ_le_of_lt h)]
  · have heq : s.curr = U := le_antisymm s.bounded (Nat.le_of_not_gt h)
    rw [State.step, dite_eq_right h, heq, min_eq_left (Nat.le_succ U)]

theorem iterate_curr (s : State K U) (n : ℕ) : (State.step^[n] s).curr = min U (s.curr + n) := by
  induction n with
  | zero => simp [s.bounded]
  | succ n ih => rw [Function.iterate_succ_apply', step_curr, ih]; omega

theorem iterate_room (s : State K U) (h : Room W s) (n : ℕ) : Room W (State.step^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_room _ ih

theorem iterate_matches (q : Word) (s : State K U) (h : Matches q s) (n : ℕ) : Matches q (State.step^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_matches _ _ ih

theorem finish_step (s : State K U) : s.step.finish = s.finish := by
  by_cases h : s.curr < U
  · conv_rhs => rw [State.finish, AIG.RefVec.fold.go, dif_pos h]
    rw [State.step, dite_eq_left h]
    rfl
  · rw [show s.step = s by simp only [State.step, dif_neg h]]

theorem finish_iterate (s : State K U) (n : ℕ) : (State.step^[n] s).finish = s.finish := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', finish_step, ih]

/-- The encoded fold performs exactly the native AND constructor call. -/
theorem foldStep_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.foldStep (s.code q W) = s.step.code q W := by
  by_cases h : s.curr < U
  · have hCall := callAnd_correct (W := W) s.aig ⟨s.acc, s.input.get s.curr h⟩
      (by unfold Room at hRoom; omega) (by unfold Room at hRoom; omega)
    rw [State.step, dite_eq_left h]
    unfold UniformBitblast.foldStep
    simp only [State.code, source_pack, index_pack, carry_pack, vector_pack, graph_pack,
      pairFst_pair, pairSnd_pair, hMatch.1, if_pos h, hMatch.2 ⟨s.curr, h⟩]
    rw [hCall]
    simp [resultWire_entryCode, resultGraph_entryCode, writeRef, fanin_mk_value]
  · rw [State.step, dite_eq_right h]
    simp only [UniformBitblast.foldStep, State.code, hMatch.1, h,
      ite_false, source_pack, index_pack, carry_pack, vector_pack, graph_pack,
      pairFst_pair, pairSnd_pair]

theorem foldIterate_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) (n : ℕ) :
    UniformBitblast.foldStep^[n] (s.code q W) = (State.step^[n] s).code q W := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, foldStep_code q _ (iterate_matches q s hMatch n)
        (iterate_room s hRoom n), Function.iterate_succ_apply']

theorem code_length_le_cap (q : Word) (s : State K U) (hRoom : Room W s) (hW : W ≤ q.length) :
    (s.code q W).length ≤ cap q := by
  have hU : U ≤ W := by unfold Room at hRoom; omega
  have hSize : s.aig.decls.size ≤ W := by unfold Room at hRoom; omega
  have hCarry : (writeRef s.acc).val ≤ W :=
    (fanin_lt_twice_size s.aig (writeRef s.acc) (valid_write_ref s.acc)).le.trans
      (by unfold Room at hRoom; omega)
  have hW2 := Nat.mul_le_mul hW hW
  have hN2 : 1 ≤ (q.length + 1) ^ 2 := by
    exact Nat.one_le_pow 2 (q.length + 1) (by omega)
  have hPow := Nat.mul_le_mul_left ((q.length + 1) ^ 2) hN2
  simp only [State.code, pack_length, pair_length, vectorCode, vector_encoded_length,
    vectorAddresses_length, UniformAIG.encoded_length, cap]
  nlinarith [s.bounded]

/-- Complete native fold agreement; all protective truncation is removed
by the actual finite native state invariant. -/
theorem foldAnd_native (aig : AIG (Fin K)) (input : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + U + 4) ≤ W) :
    UniformBitblast.foldAnd (pair (vectorCode W input) (UniformAIG.encode W aig)) =
      entryCode W (AIG.RefVec.fold aig input AIG.mkAndCached) := by
  let q := pair (vectorCode W input) (UniformAIG.encode W aig)
  let start : State K U := ⟨aig, 0, by omega, aig.mkConstCached true, input⟩
  have hNativeRoom : Room W start := by simpa [Room, start] using hRoom
  have hEntries : ∀ v ∈ vectorAddresses input, v ≤ W := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (fanin_lt_twice_size aig (writeWord input i) (input.hrefs i.isLt)).le.trans (by omega)
  have hCount : UniformVectorTable.length (vectorCode W input) = U := by
    simp [vectorCode, UniformVectorTable.encode, UniformVectorTable.length,
      UniformNatTable.slot_encode, min_eq_left (by omega : U ≤ W)]
  have hMatch : Matches q start := by
    refine ⟨?_, ?_⟩
    · simpa only [q, pairFst_pair] using hCount
    · intro i
      have hGet := vectorCode_get (writeWord input) (by omega : U ≤ W) hEntries i
      simpa [q, start, registerCode, vectorCode, vectorAddresses, writeWord, AIG.RefVec.get, writeRef,
        fanin_mk_value, fanin_value] using hGet
  have hInit : UniformBitblast.foldInit q = start.code q W := by
    simp [UniformBitblast.foldInit, start, State.code, q, writeRef, AIG.mkConstCached, fanin_mk_value]
  have hWidth : W ≤ q.length := by
    simp [q, pair_length, vectorCode, vector_encoded_length, UniformAIG.encoded_length]
    omega
  have hBounds : ∀ n ≤ UniformBitblast.foldCount q,
      (UniformBitblast.foldStep^[n] (UniformBitblast.foldInit q)).length ≤ cap q := by
    intro n hn
    rw [hInit, foldIterate_code q start hMatch hNativeRoom]
    exact code_length_le_cap q _ (iterate_room start hNativeRoom n) hWidth
  rw [UniformBitblast.foldAnd, UniformBoundedLoop.run_exact _ _ _ _ q hBounds, hInit]
  have hRounds : UniformBitblast.foldCount q = U := by simpa [UniformBitblast.foldCount, q] using hCount
  rw [hRounds, foldIterate_code q start hMatch hNativeRoom]
  have hEnd : (State.step^[U] start).curr = U := by rw [iterate_curr]; simp [start]
  have hFinish : UniformBitblast.foldFinish ((State.step^[U] start).code q W) =
      entryCode W ((State.step^[U] start).finish) := by
    let last := State.step^[U] start
    have hStop : ¬last.curr < U := by change ¬(State.step^[U] start).curr < U; omega
    change UniformBitblast.foldFinish (last.code q W) = entryCode W last.finish
    rw [State.finish, AIG.RefVec.fold.go, dite_eq_right hStop]
    simp only [UniformBitblast.foldFinish, State.code,
      entryCode, carry_pack, graph_pack, pairSnd_pair, writeRef, fanin_mk_value]
  rw [hFinish, finish_iterate]
  rfl

/-- Exact two-pass equality agreement with sharp 4U node room. -/
theorem equal_correct_linear (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : K + U + 2 * (aig.decls.size + 4 * U + 10) ≤ W)
    (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.equal (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.equal a b aig) := by
  let lhs := readWord aig a
  let rhs := readWord aig b
  let zipped := AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkBEqCached
  have hZip := mapVector_native (W := W) false aig (aig.mkConstCached false) lhs rhs (by omega)
  have hSize := StdBitblastVectorBounds.zip_size aig ⟨lhs, rhs⟩ AIG.mkBEqCached 3 StdBitblastNodeBounds.mkBEq_size
  have hFold := foldAnd_native (W := W) zipped.aig zipped.vec (by dsimp [zipped] at *; omega)
  unfold UniformBitblast.equal
  rw [show UniformBitblast.mapVector false (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
      runCode .word W (writeWord zipped.vec, zipped.aig) by
    simpa [UniformBitblastMapCorrectness.request, lhs, rhs, zipped,
      readWord_addresses aig a ha, readWord_addresses aig b hb,
      AIG.mkConstCached, writeRef, fanin_mk_value] using hZip]
  simpa [runCode, registerCode, vectorCode, vectorAddresses, AIGRawBuilder.equal,
    wordPredicate, Std.Tactic.BVDecide.BVPred.mkEq, zipped, lhs, rhs,
    entryCode, writeRef, fanin_mk_value] using hFold

/-- Public equality backend contract under the shared coarse room. -/
theorem equal_correct (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.equal (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.equal a b aig) := by
  apply equal_correct_linear aig a b _ ha hb
  unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
  nlinarith

end FairDivision.Optimization.UniformBitblastEquality
