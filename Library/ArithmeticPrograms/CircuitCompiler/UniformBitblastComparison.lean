import ArithmeticPrograms.CircuitCompiler.UniformBitblastNotWiring

/-!
# Exact native unsigned comparison

The physical loop is Std's carry-only addition of lhs and complemented rhs,
with incoming true and complemented outgoing carry. No sum circuit is
constructed. The full cached graph is retained through literal vector
complementation, and every protected-loop state fits its original cap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace FairDivision.Optimization.UniformBitblastComparison

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable UniformCompilerTemplate
open Std.Tactic.BVDecide Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative
open UniformBitblastMapCorrectness UniformBitblastNotWiring

abbrev Word := List Bool
variable {K U W : ℕ}

structure State (K U : ℕ) where
  aig : AIG (Fin K)
  curr : ℕ
  bounded : curr ≤ U
  lhs : AIG.RefVec aig U
  rhs : AIG.RefVec aig U
  cin : AIG.Ref aig

def State.step (s : State K U) : State K U :=
  if h : s.curr < U then
    let next := mkFullAdderCarry s.aig ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
    let hle := AIG.LawfulOperator.le_size (f := mkFullAdderCarry) s.aig
      ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
    ⟨next.aig, s.curr + 1, by omega, s.lhs.cast hle, s.rhs.cast hle, next.ref⟩
  else s

def Matches (q : Word) (s : State K U) : Prop :=
  UniformVectorTable.requestWidth q = U ∧
    (∀ i : Fin U, UniformVectorTable.left q i.val = (writeRef (s.lhs.get i.val i.isLt)).val) ∧
    (∀ i : Fin U, flip (UniformVectorTable.right q i.val) = (writeRef (s.rhs.get i.val i.isLt)).val)

def State.code (q : Word) (W : ℕ) (s : State K U) : Word :=
  pack q s.curr (writeRef s.cin).val
    (pair (UniformVectorTable.encode W []) (UniformAIG.encode W s.aig))

def Room (W : ℕ) (s : State K U) : Prop :=
  K + U + 2 * (s.aig.decls.size + 6 * (U - s.curr) + 12) ≤ W

def State.finish (s : State K U) : AIG.Entrypoint (Fin K) :=
  mkOverflowBit.go s.aig s.lhs s.rhs s.curr s.cin

theorem step_matches (q : Word) (s : State K U) (h : Matches q s) : Matches q s.step := by
  unfold State.step
  split <;> simpa [Matches, AIG.RefVec.get, AIG.RefVec.cast, AIG.RefVec.cast', writeRef] using h

theorem step_room (s : State K U) (hRoom : Room W s) : Room W s.step := by
  unfold State.step
  split
  next h =>
    have hSize := StdBitblastNodeBounds.fullAdderCarry_size s.aig
      ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩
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
  · conv_rhs => rw [State.finish, mkOverflowBit.go, dite_eq_left h]
    rw [State.step, dite_eq_left h]
    rfl
  · rw [State.step, dite_eq_right h]

theorem finish_iterate (s : State K U) (n : ℕ) : (State.step^[n] s).finish = s.finish := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', finish_step, ih]

theorem lessStep_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.lessStep (s.code q W) = s.step.code q W := by
  by_cases h : s.curr < U
  · have hCall := fullAdderCarry_correct (W := W) s.aig
      ⟨s.lhs.get s.curr h, s.rhs.get s.curr h, s.cin⟩ (by unfold Room at hRoom; omega)
    rw [State.step, dite_eq_left h]
    unfold UniformBitblast.lessStep
    simp only [State.code, source_pack, index_pack, carry_pack, graph_pack, vector_pack,
      pairFst_pair, pairSnd_pair, hMatch.1, if_pos h,
      hMatch.2.1 ⟨s.curr, h⟩, hMatch.2.2 ⟨s.curr, h⟩]
    rw [hCall]
    simp [resultWire_entryCode, resultGraph_entryCode, writeRef, fanin_mk_value]
  · rw [State.step, dite_eq_right h]
    simp only [UniformBitblast.lessStep, State.code, source_pack, index_pack, carry_pack,
      graph_pack, vector_pack, pairFst_pair, pairSnd_pair, hMatch.1, h, ite_false]

theorem lessIterate_code (q : Word) (s : State K U) (hMatch : Matches q s) (hRoom : Room W s) (n : ℕ) :
    UniformBitblast.lessStep^[n] (s.code q W) = (State.step^[n] s).code q W := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, lessStep_code q _ (iterate_matches q s hMatch n)
        (iterate_room s hRoom n), Function.iterate_succ_apply']

theorem code_length_le_cap (q : Word) (s : State K U) (hRoom : Room W s) (hW : W ≤ q.length) :
    (s.code q W).length ≤ cap q := by
  have hSize : s.aig.decls.size ≤ W := by unfold Room at hRoom; omega
  have hCarry : (writeRef s.cin).val ≤ W :=
    (fanin_lt_twice_size s.aig (writeRef s.cin) (valid_write_ref s.cin)).le.trans (by unfold Room at hRoom; omega)
  have hU : U ≤ W := by unfold Room at hRoom; omega
  have hN : 1 ≤ (q.length + 1)^2 := Nat.one_le_pow 2 _ (by omega)
  have hPow := Nat.mul_le_mul_left ((q.length+1)^2) hN
  have hW2 := Nat.mul_le_mul hW hW
  simp only [State.code, pack_length, pair_length, vector_encoded_length, List.length_nil,
    UniformAIG.encoded_length, cap]
  nlinarith [s.bounded]

/-- Exact comparison agreement under its sharp carry-only graph envelope. -/
theorem less_correct_linear (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : K + U + 2 * (aig.decls.size + 6 * U + 12) ≤ W)
    (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.less (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.less a b aig) := by
  let lhs := readWord aig a
  let rhs := readWord aig b
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  let neg := blastNot aig rhs
  let hle := AIG.LawfulVecOperator.le_size (f := blastNot) aig rhs
  let start : State K U := ⟨neg.aig, 0, by omega, lhs.cast hle, neg.vec, neg.aig.mkConstCached true⟩
  have hRead := initial_matches (W := W) aig (aig.mkConstCached false) lhs rhs (by omega)
  have hMatch : Matches q start := by
    refine ⟨hRead.1, ?_, ?_⟩
    · intro i
      change UniformVectorTable.left q i.val =
        (writeRef ((lhs.cast hle).get i.val i.isLt)).val
      rw [AIG.RefVec.get_cast, UniformAIG.writeRef_cast]
      exact hRead.2.2.1 i
    · intro i
      exact (congrArg UniformAIG.flip (hRead.2.2.2 i)).trans (blastNot_address aig rhs i).symm
  have hNativeRoom : Room W start := by simpa [Room, start, neg, blastNot_graph] using hRoom
  have hGraph : Complexity.pairFst q = UniformAIG.encode W aig := by
    simp [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request]
  have hOne (g : AIG (Fin K)) : (writeRef (g.mkConstCached true)).val = 1 := by
    simp [AIG.mkConstCached, writeRef, fanin_mk_value]
  have hInit : UniformBitblast.lessInit q = start.code q W := by
    simp only [UniformBitblast.lessInit, UniformBitblast.emptyResult, UniformVectorTable.produce_eq,
      hGraph, UniformAIG.encode, UniformNatTable.width_encode, start, State.code, neg, hOne,
      blastNot_graph, List.range_zero, List.map_nil]
  have hW : W ≤ q.length := width_le_request_length aig (aig.mkConstCached false) lhs rhs
  have hBounds : ∀ n ≤ UniformVectorTable.requestWidth q,
      (UniformBitblast.lessStep^[n] (UniformBitblast.lessInit q)).length ≤ cap q := by
    intro n hn
    rw [hInit, lessIterate_code q start hMatch hNativeRoom]
    exact code_length_le_cap q _ (iterate_room start hNativeRoom n) hW
  have hQ : q = UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b) := by
    simp [q, UniformBitblastMapCorrectness.request, lhs, rhs,
      readWord_addresses aig a ha, readWord_addresses aig b hb, AIG.mkConstCached, writeRef, fanin_mk_value]
  rw [← hQ, UniformBitblast.less, UniformBoundedLoop.run_exact _ _ _ _ q hBounds,
    hInit, hRead.1, lessIterate_code q start hMatch hNativeRoom]
  have hEnd : (State.step^[U] start).curr = U := by rw [iterate_curr]; simp [start]
  have hFinish : UniformBitblast.foldFinish ((State.step^[U] start).code q W) =
      entryCode W (State.step^[U] start).finish := by
    let last := State.step^[U] start
    have hStop : ¬last.curr < U := by change ¬(State.step^[U] start).curr < U; omega
    change UniformBitblast.foldFinish (last.code q W) = entryCode W last.finish
    rw [State.finish, mkOverflowBit.go, dite_eq_right hStop]
    simp only [UniformBitblast.foldFinish, State.code, entryCode, carry_pack, graph_pack,
      pairSnd_pair, writeRef, fanin_mk_value]
  rw [hFinish, finish_iterate, complementedResult_entryCode]
  simp only [State.finish, start, neg, hle, lhs, rhs, AIGRawBuilder.less, wordPredicate,
    BVPred.mkUlt, mkOverflowBit, AIG.mkNotCached, entryCode, runCode, registerCode,
    writeRef, fanin_mk_value]

/-- Actual shared-backend unsigned comparison entry. -/
theorem less_correct (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.less (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode (U := U) .bit W (AIGRawBuilder.less a b aig) := by
  apply less_correct_linear aig a b _ ha hb
  unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
  nlinarith

end FairDivision.Optimization.UniformBitblastComparison
