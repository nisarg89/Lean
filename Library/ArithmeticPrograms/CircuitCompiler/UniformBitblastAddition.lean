import ArithmeticPrograms.CircuitCompiler.UniformBitblastKnownOrder
import Mathlib.Tactic

/-!
# Exact native ripple-carry addition, including Std's operand swap

A native prefix state mirrors blastAdd.go. Its saved sum vector and carry
encode the actual full-adder outputs. Exact scalar helper correctness,
backward graph casts and a sharp 12U node envelope identify every source
step. The source's countKnown test is proved identical to Std's test, so
its final cache/declaration sequence is literal, not merely equivalent.

-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.Optimization.UniformBitblastAddition

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative
open UniformBitblastMapCorrectness UniformBitblastKnownOrder UniformCompilerTemplate

abbrev Word := List Bool
variable {K U W : ℕ}

structure State (K U : ℕ) where
  aig : AIG (Fin K)
  curr : ℕ
  bounded : curr ≤ U
  lhs : AIG.RefVec aig U
  rhs : AIG.RefVec aig U
  cin : AIG.Ref aig
  acc : AIG.RefVec aig curr

def State.step (s : State K U) : State K U :=
  if h : s.curr < U then
    let next := mkFullAdder s.aig ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
    ⟨next.aig, s.curr + 1, by omega, s.lhs.cast next.hle, s.rhs.cast next.hle,
      next.cout, (s.acc.cast next.hle).push next.out⟩
  else s

def Matches (q : Word) (s : State K U) : Prop :=
  UniformVectorTable.requestWidth q = U ∧
    (∀ i : Fin U, UniformVectorTable.left q i.val = (writeRef (s.lhs.get i.val i.isLt)).val) ∧
    (∀ i : Fin U, UniformVectorTable.right q i.val = (writeRef (s.rhs.get i.val i.isLt)).val)

def State.code (q : Word) (W : ℕ) (s : State K U) : Word :=
  pack q s.curr (writeRef s.cin).val (pair (vectorCode W s.acc) (UniformAIG.encode W s.aig))

def Room (W : ℕ) (s : State K U) : Prop :=
  K + U + 2 * (s.aig.decls.size + 12 * (U - s.curr) + 24) ≤ W

def State.finish (s : State K U) : AIG.RefVecEntry (Fin K) U :=
  blastAdd.go s.aig s.lhs s.rhs s.curr s.bounded s.cin s.acc

theorem step_matches (q : Word) (s : State K U) (h : Matches q s) : Matches q s.step := by
  unfold State.step
  split <;> simpa [Matches, AIG.RefVec.get, AIG.RefVec.cast, AIG.RefVec.cast', writeRef] using h

theorem step_room (s : State K U) (hRoom : Room W s) : Room W s.step := by
  unfold State.step
  split
  next h =>
    have hSize := StdBitblastNodeBounds.fullAdder_size s.aig ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
    have hDiff : U - s.curr = (U - (s.curr + 1)) + 1 := by omega
    dsimp [Room] at hRoom ⊢
    omega
  next h => exact hRoom

@[simp] theorem step_curr (s : State K U) : s.step.curr = min U (s.curr + 1) := by
  by_cases h : s.curr < U
  · simp only [State.step, dite_eq_left h, min_eq_right (Nat.succ_le_of_lt h)]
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
  · conv_rhs => rw [State.finish, blastAdd.go, dite_eq_left h]
    rw [State.step, dite_eq_left h]
    rfl
  · rw [State.step, dite_eq_right h]

theorem finish_iterate (s : State K U) (n : ℕ) : (State.step^[n] s).finish = s.finish := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', finish_step, ih]

/-- Exact physical sum/carry/graph transition, with no abstract adder call. -/
theorem addStep_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.addStep (s.code q W) = s.step.code q W := by
  by_cases h : s.curr < U
  · let input : FullAdderInput s.aig := ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
    let next := mkFullAdder s.aig input
    have hSize := StdBitblastNodeBounds.fullAdder_size s.aig input
    have hFull := fullAdder_correct (W := W) s.aig input (by unfold Room at hRoom; omega)
    have hOut : (writeRef next.out).val ≤ W :=
      (fanin_lt_twice_size next.aig (writeRef next.out) (valid_write_ref next.out)).le.trans (by unfold Room at hRoom; dsimp [next] at *; omega)
    have hCarry : (writeRef next.cout).val ≤ W :=
      (fanin_lt_twice_size next.aig (writeRef next.cout) (valid_write_ref next.cout)).le.trans (by unfold Room at hRoom; dsimp [next] at *; omega)
    have hSumRead : slot (pairFst (fullAdderCode W next)) 0 = (writeRef next.out).val := by
      simp [fullAdderCode, UniformNatTable.slot_encode, min_eq_left hOut]
    have hCarryRead : slot (pairFst (fullAdderCode W next)) 1 = (writeRef next.cout).val := by
      simp [fullAdderCode, UniformNatTable.slot_encode, min_eq_left hCarry]
    have hEntries : ∀ r ∈ vectorAddresses s.acc, r ≤ W := by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact (fanin_lt_twice_size s.aig (writeWord s.acc i) (s.acc.hrefs i.isLt)).le.trans (by unfold Room at hRoom; omega)
    have hPush : push (vectorCode W s.acc) (writeRef next.out).val =
        vectorCode W ((s.acc.cast next.hle).push next.out) := by
      rw [vectorCode, push_encode W (vectorAddresses s.acc) (writeRef next.out).val
        (by simp; unfold Room at hRoom; omega) hEntries hOut]
      simp [vectorCode]
    rw [State.step, dite_eq_left h]
    unfold UniformBitblast.addStep
    simp only [State.code, source_pack, index_pack, carry_pack, graph_pack, vector_pack,
      pairFst_pair, pairSnd_pair, hMatch.1, if_pos h,
      hMatch.2.1 ⟨s.curr, h⟩, hMatch.2.2 ⟨s.curr, h⟩]
    rw [hFull, hSumRead, hCarryRead]
    simp only [fullAdderCode, pairSnd_pair]
    rw [hPush]
  · rw [State.step, dite_eq_right h]
    simp only [UniformBitblast.addStep, State.code, source_pack, index_pack, carry_pack,
      graph_pack, vector_pack, pairFst_pair, pairSnd_pair, hMatch.1, h, ite_false]

theorem addIterate_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) (n : ℕ) :
    UniformBitblast.addStep^[n] (s.code q W) = (State.step^[n] s).code q W := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, addStep_code q _ (iterate_matches q s hMatch n)
        (iterate_room s hRoom n), Function.iterate_succ_apply']

theorem code_length_le_cap (q : Word) (s : State K U) (hRoom : Room W s) (hW : W ≤ q.length) :
    (s.code q W).length ≤ cap q := by
  have hU : U ≤ W := by unfold Room at hRoom; omega
  have hSize : s.aig.decls.size ≤ W := by unfold Room at hRoom; omega
  have hCarry : (writeRef s.cin).val ≤ W :=
    (fanin_lt_twice_size s.aig (writeRef s.cin) (valid_write_ref s.cin)).le.trans (by unfold Room at hRoom; omega)
  have hW2 := Nat.mul_le_mul hW hW
  have hN2 : 1 ≤ (q.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hPow := Nat.mul_le_mul_left ((q.length + 1) ^ 2) hN2
  simp only [State.code, pack_length, pair_length, vectorCode, vector_encoded_length,
    vectorAddresses_length, UniformAIG.encoded_length, cap]
  nlinarith [s.bounded]

/-- The ordered source run is exactly Std's unswapped ripple-carry blast.
The original and ordered request have the same length, so their protective
caps are identical. -/
theorem add_from_ordered (original : Word) (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 12 * U + 24) ≤ W)
    (hOrder : UniformBitblast.orderedRequest original =
      UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs)
    (hLength : (UniformBitblast.orderedRequest original).length = original.length) :
    UniformBitblast.add original = runCode .word W
      (writeWord (blastAdd.blast aig ⟨lhs, rhs⟩).vec, (blastAdd.blast aig ⟨lhs, rhs⟩).aig) := by
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  let start : State K U := ⟨aig, 0, by omega, lhs, rhs, aig.mkConstCached false, .emptyWithCapacity U⟩
  have hRead := initial_matches (W := W) aig (aig.mkConstCached false) lhs rhs (by omega)
  have hMatch : Matches q start := ⟨hRead.1, hRead.2.2.1, hRead.2.2.2⟩
  have hNativeRoom : Room W start := by simpa [Room, start] using hRoom
  have hInit : UniformBitblast.addInit original = start.code q W := by
    rw [UniformBitblast.addInit, hOrder]
    simp [UniformBitblast.mapInit, UniformBitblast.emptyResult, UniformVectorTable.produce_eq,
      q, UniformBitblastMapCorrectness.request, UniformVectorTable.request, start, State.code,
      vectorCode, vectorAddresses, UniformVectorTable.addresses, writeWord, AIG.mkConstCached,
      AIG.RefVec.emptyWithCapacity, writeRef, fanin_mk_value, UniformAIG.encode]
  have hCount : UniformBitblast.orderedWidth original = U := by
    rw [UniformBitblast.orderedWidth, hOrder]
    exact hRead.1
  have hLength' : q.length = original.length := by
    simpa only [hOrder] using hLength
  have hCap : cap q = cap original := by simp only [cap, hLength']
  have hWidth : W ≤ q.length := width_le_request_length aig (aig.mkConstCached false) lhs rhs
  have hBounds : ∀ n ≤ UniformBitblast.orderedWidth original,
      (UniformBitblast.addStep^[n] (UniformBitblast.addInit original)).length ≤ cap original := by
    intro n hn
    rw [hInit, addIterate_code q start hMatch hNativeRoom]
    exact (code_length_le_cap q _ (iterate_room start hNativeRoom n) hWidth).trans_eq hCap
  rw [UniformBitblast.add, UniformBoundedLoop.run_exact _ _ _ _ original hBounds,
    hInit, hCount, addIterate_code q start hMatch hNativeRoom]
  have hEnd : (State.step^[U] start).curr = U := by rw [iterate_curr]; simp [start]
  have hFinish (last : State K U) (hLast : last.curr = U) :
      value (last.code q W) = runCode .word W (writeWord last.finish.vec, last.finish.aig) := by
    rcases last with ⟨aig', curr, hcurr, lhs', rhs', cin, acc⟩
    change curr = U at hLast
    subst curr
    rw [State.finish, blastAdd.go, dite_eq_right (Nat.lt_irrefl U)]
    simp [State.code, runCode, registerCode, vectorCode, vectorAddresses]
  rw [hFinish _ hEnd, finish_iterate]
  rfl

/-- Exact addition agreement with Std's original countKnown swap. -/
theorem add_correct_linear (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : K + U + 2 * (aig.decls.size + 12 * U + 24) ≤ W)
    (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.add (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.add a b aig) := by
  let lhs := readWord aig a
  let rhs := readWord aig b
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  have hQ : q = UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b) := by
    simp [q, UniformBitblastMapCorrectness.request, lhs, rhs,
      readWord_addresses aig a ha, readWord_addresses aig b hb, AIG.mkConstCached, writeRef, fanin_mk_value]
  have hOrder := orderedRequest_native (W := W) aig lhs rhs (by omega)
  have hLength := orderedRequest_length (W := W) aig lhs rhs (by omega)
  rw [← hQ]
  let t := blastAdd aig ⟨lhs, rhs⟩
  change UniformBitblast.add q = runCode .word W (writeWord t.vec, t.aig)
  by_cases hKeep : AIG.RefVec.countKnown aig lhs < AIG.RefVec.countKnown aig rhs
  · have h := add_from_ordered q aig lhs rhs hRoom (by simpa only [hKeep, ite_true] using hOrder) hLength
    have ht : t = blastAdd.blast aig ⟨lhs, rhs⟩ := by
      change blastAdd aig ⟨lhs, rhs⟩ = _
      rw [blastAdd, ite_eq_left hKeep]
    rw [ht]
    exact h
  · have h := add_from_ordered q aig rhs lhs hRoom (by simpa only [hKeep, ite_false] using hOrder) hLength
    have ht : t = blastAdd.blast aig ⟨rhs, lhs⟩ := by
      change blastAdd aig ⟨lhs, rhs⟩ = _
      rw [blastAdd, ite_eq_right hKeep]
    rw [ht]
    exact h

/-- Public addition backend entry under the shared coarse primitive room. -/
theorem add_correct (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.add (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.add a b aig) := by
  apply add_correct_linear aig a b _ ha hb
  unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
  nlinarith

end FairDivision.Optimization.UniformBitblastAddition
