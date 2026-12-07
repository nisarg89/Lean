import ArithmeticPrograms.CircuitCompiler.UniformBitblastMultiplyRequests

/-!
# Exact optimized native multiplication and the completed word backend

The source and native implementations perform the same strict known-count
swap, the same first-bit conditional, the same skipped false-bit rounds,
and the same shift/add/select rounds. Canonical protected states obey the
original input's cap, so all-word totalization leaves this construction
literally unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.Optimization.UniformBitblastMultiplication

open Std.Sat AIGRawBuilder UniformAIG UniformNatTable UniformCompilerTemplate
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastFrames UniformBitblastMapNative UniformBitblastMapCorrectness
open UniformBitblastKnownOrder UniformBitblastNotWiring
open UniformBitblastMultiplyNative UniformBitblastMultiplyRequests
open Complexity

abbrev Word := List Bool
variable {K U W : ℕ}

theorem mul_from_ordered (original : Word) (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : PrimitiveRoom W aig U)
    (hOrder : UniformBitblast.orderedRequest original = request W aig (aig.mkConstCached false) lhs rhs)
    (hLength : (UniformBitblast.orderedRequest original).length = original.length) :
    UniformBitblast.mul original = runCode .word W
      (writeWord (blastMul.blast aig ⟨lhs, rhs⟩).vec, (blastMul.blast aig ⟨lhs, rhs⟩).aig) := by
  let q := request W aig (aig.mkConstCached false) lhs rhs
  have hRead := initial_matches (W := W) aig (aig.mkConstCached false) lhs rhs (by
    unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom; nlinarith)
  have hCount : UniformBitblast.orderedWidth original = U := by
    rw [UniformBitblast.orderedWidth, hOrder]; exact hRead.1
  have hCap : cap q = cap original := by
    have hqLength : q.length = original.length := (congrArg List.length hOrder).symm.trans hLength
    simp only [cap, hqLength]
  have hW : W ≤ q.length := width_le_request_length (W := W) aig (aig.mkConstCached false) lhs rhs
  by_cases hZero : U = 0
  · subst hZero
    let start : UniformBitblastMultiplyNative.State K 0 :=
      ⟨aig, 0, by omega, lhs, rhs, .empty⟩
    have hStartRoom : UniformBitblastMultiplyNative.Room W start := by
      dsimp [UniformBitblastMultiplyNative.Room, start]
      unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
      nlinarith
    have hInit : UniformBitblast.mulInit original = start.code q W := by
      have hGraph : pairFst q = UniformAIG.encode W aig := by
        simp [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request]
      have hWidth : width (UniformAIG.encode W aig) = W := by simp [UniformAIG.encode]
      have hQWidth : UniformVectorTable.requestWidth q = 0 := hRead.1
      unfold UniformBitblast.mulInit
      rw [hOrder]
      change (if UniformVectorTable.requestWidth q = 0 then pack q 0 0 (UniformBitblast.emptyResult q)
        else pack q 1 0 (UniformBitblast.select (UniformBitblast.mulFirstRequest q))) = _
      rw [hQWidth, if_pos rfl]
      simp [UniformBitblast.emptyResult, UniformVectorTable.produce_eq, hGraph, hWidth,
        UniformBitblastMultiplyNative.State.code, start, vectorCode, vectorAddresses, UniformVectorTable.addresses]
    have hBounds : ∀ n ≤ UniformBitblast.mulRounds original,
        (UniformBitblast.mulStep^[n] (UniformBitblast.mulInit original)).length ≤ cap original := by
      intro n hn
      have hn0 : n = 0 := by simpa [UniformBitblast.mulRounds, hCount] using hn
      subst n
      rw [Function.iterate_zero, id_eq, hInit]
      exact (code_length_le_cap q start hStartRoom hW).trans_eq hCap
    rw [UniformBitblast.mul, UniformBoundedLoop.run_exact _ _ _ _ original hBounds]
    simp [UniformBitblast.mulRounds, hCount, hInit, start,
      UniformBitblastMultiplyNative.State.code, blastMul.blast, runCode, registerCode,
      vectorCode, vectorAddresses]
  · have hU : 0 < U := by omega
    let zero := blastConst aig (0 : BitVec U)
    let first := AIG.RefVec.ite aig ⟨rhs.get 0 hU, lhs, zero⟩
    let hFirst := AIG.LawfulVecOperator.le_size (f := AIG.RefVec.ite) aig
      ⟨rhs.get 0 hU, lhs, zero⟩
    let start : UniformBitblastMultiplyNative.State K U :=
      ⟨first.aig, 1, by omega, lhs.cast hFirst, rhs.cast hFirst, first.vec⟩
    have hFirstSize := StdBitblastVectorBounds.ite_size aig ⟨rhs.get 0 hU, lhs, zero⟩
    have hStartRoom : UniformBitblastMultiplyNative.Room W start := by
      unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
      dsimp only [UniformBitblastMultiplyNative.Room, start]
      have hBound : first.aig.decls.size ≤ aig.decls.size + 3 * U := hFirstSize
      have hReserve := Nat.mul_le_mul_left (15 * U) (Nat.sub_le U 1)
      nlinarith
    have hMatch : Matches q start := by
      refine ⟨hRead.1, ?_, ?_⟩
      · intro i
        simpa only [start, UniformBitblastMapCorrectness.initial, AIG.RefVec.get_cast,
          UniformBitblastMapNative.writeRef_cast] using hRead.2.2.1 i
      · intro i
        simpa only [start, UniformBitblastMapCorrectness.initial, AIG.RefVec.get_cast,
          UniformBitblastMapNative.writeRef_cast] using hRead.2.2.2 i
    have hFirstRequest := firstRequest_native (W := W) aig lhs rhs hU (by
      unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom; nlinarith)
    have hFirstCall := select_correct_linear (W := W) aig (writeRef (rhs.get 0 hU))
      (writeWord lhs) (writeWord zero)
      (by unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom; nlinarith)
      (valid_write_ref _) (valid_write_word _) (valid_write_word _)
    have hInit : UniformBitblast.mulInit original = start.code q W := by
      have hQWidth : UniformVectorTable.requestWidth q = U := hRead.1
      have hNativeInput : (⟨readRef aig (writeRef (rhs.get 0 hU)), readWord aig (writeWord lhs),
          readWord aig (writeWord zero)⟩ : AIG.RefVec.IfInput aig U) = ⟨rhs.get 0 hU, lhs, zero⟩ := by
        rw [read_write_ref, read_write_vector, read_write_vector]
      have hNative : AIGRawBuilder.wordConditional (writeRef (rhs.get 0 hU))
          (writeWord lhs) (writeWord zero) aig = (writeWord first.vec, first.aig) :=
        congrArg (fun input : AIG.RefVec.IfInput aig U =>
          let entry := AIG.RefVec.ite aig input
          (writeWord entry.vec, entry.aig)) hNativeInput
      have hCall : UniformBitblast.select (UniformBitblast.mulFirstRequest q) =
          pair (vectorCode W first.vec) (UniformAIG.encode W first.aig) := by
        calc
          _ = UniformBitblast.select (UniformVectorTable.request (UniformAIG.encode W aig) U
            (writeRef (rhs.get 0 hU)).val (vectorAddresses lhs) (vectorAddresses zero)) :=
              congrArg UniformBitblast.select hFirstRequest
          _ = runCode .word W (AIGRawBuilder.wordConditional (writeRef (rhs.get 0 hU))
                (writeWord lhs) (writeWord zero) aig) := hFirstCall
          _ = _ := congrArg (fun r : AIGRawBuilder.Word U × AIG (Fin K) => runCode .word W r) hNative
      unfold UniformBitblast.mulInit
      rw [hOrder]
      change (if UniformVectorTable.requestWidth q = 0 then pack q 0 0 (UniformBitblast.emptyResult q)
        else pack q 1 0 (UniformBitblast.select (UniformBitblast.mulFirstRequest q))) = _
      rw [hQWidth, if_neg hZero, hCall]
      rfl
    have hBounds : ∀ n ≤ UniformBitblast.mulRounds original,
        (UniformBitblast.mulStep^[n] (UniformBitblast.mulInit original)).length ≤ cap original := by
      intro n hn
      rw [hInit, mulIterate_code q start hMatch hStartRoom]
      exact (code_length_le_cap q _ (iterate_room start hStartRoom n) hW).trans_eq hCap
    rw [UniformBitblast.mul, UniformBoundedLoop.run_exact _ _ _ _ original hBounds,
      hInit, UniformBitblast.mulRounds, hCount, mulIterate_code q start hMatch hStartRoom]
    have hEnd : (UniformBitblastMultiplyNative.State.step^[U-1] start).curr = U := by
      rw [UniformBitblastMultiplyNative.iterate_curr]
      simp [start]
      omega
    let last := UniformBitblastMultiplyNative.State.step^[U - 1] start
    have hStop : ¬ last.curr < U := by
      change ¬ (UniformBitblastMultiplyNative.State.step^[U - 1] start).curr < U
      rw [hEnd]
      exact Nat.lt_irrefl _
    have hNativeFinish : last.finish = ⟨last.aig, last.acc⟩ := by
      rw [UniformBitblastMultiplyNative.State.finish, blastMul.go, dite_eq_right hStop]
    have hFinish : UniformBitblastFrames.value ((UniformBitblastMultiplyNative.State.step^[U-1] start).code q W) =
        runCode .word W (writeWord (UniformBitblastMultiplyNative.State.step^[U-1] start).finish.vec,
          (UniformBitblastMultiplyNative.State.step^[U-1] start).finish.aig) := by
      change UniformBitblastFrames.value (last.code q W) =
        runCode .word W (writeWord last.finish.vec, last.finish.aig)
      rw [hNativeFinish]
      simp [UniformBitblastMultiplyNative.State.code, runCode, registerCode, vectorCode,
        vectorAddresses]
    rw [hFinish, UniformBitblastMultiplyNative.finish_iterate]
    rw [UniformBitblastMultiplyNative.State.finish, blastMul.blast, dite_eq_right hZero]

/-- Exact multiplication agreement under the common quadratic primitive
room, including the original strict-count optimization and its tie case. -/
theorem mul_correct (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.mul (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.mul a b aig) := by
  let lhs := readWord aig a
  let rhs := readWord aig b
  let q := request W aig (aig.mkConstCached false) lhs rhs
  have hQ : q = UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b) := by
    simp [q, UniformBitblastMapCorrectness.request, lhs, rhs, readWord_addresses aig a ha, readWord_addresses aig b hb,
      AIG.mkConstCached, writeRef, fanin_mk_value]
  have hSharp : K + U + 2 * (aig.decls.size + 3*U + 10) ≤ W := by
    unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
    nlinarith
  have hOrder := orderedRequest_native aig lhs rhs hSharp
  have hLength := orderedRequest_length aig lhs rhs hSharp
  rw [← hQ]
  by_cases hKeep : AIG.RefVec.countKnown aig lhs < AIG.RefVec.countKnown aig rhs
  · have h := mul_from_ordered q aig lhs rhs hRoom (by simpa [hKeep] using hOrder) hLength
    have hBlast : blastMul aig ⟨lhs, rhs⟩ = blastMul.blast aig ⟨lhs, rhs⟩ := by
      unfold blastMul
      rw [if_pos hKeep]
    exact h.trans (congrArg (fun e : AIG.RefVecEntry (Fin K) U => runCode .word W (writeWord e.vec, e.aig)) hBlast.symm)
  · have h := mul_from_ordered q aig rhs lhs hRoom (by simpa [hKeep] using hOrder) hLength
    have hBlast : blastMul aig ⟨lhs, rhs⟩ = blastMul.blast aig ⟨rhs, lhs⟩ := by
      unfold blastMul
      rw [if_neg hKeep]
    exact h.trans (congrArg (fun e : AIG.RefVecEntry (Fin K) U => runCode .word W (writeWord e.vec, e.aig)) hBlast.symm)

end FairDivision.Optimization.UniformBitblastMultiplication
