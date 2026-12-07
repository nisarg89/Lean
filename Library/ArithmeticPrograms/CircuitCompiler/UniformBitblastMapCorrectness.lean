import ArithmeticPrograms.CircuitCompiler.UniformBitblastMapNative
import Mathlib.Tactic

/-!
# Exact encoded/native agreement for conditional and BEq zip loops

Every protected source transition is identified with the corresponding
native cached constructor, and the native state-size invariant removes all
protective clipping. The result is the literal Std output graph, cache and
raw address vector. This closes the conditional backend entry and supplies
the exact first pass of the equality backend.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace FairDivision.Optimization.UniformBitblastMapCorrectness

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative UniformCompilerTemplate

abbrev Word := List Bool
variable {K U W : ℕ}

/-- A source-loop step is exactly one native-loop step on canonical states. -/
theorem mapStep_code (mode : Bool) (q : Word) (s : State K U)
    (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.mapStep mode (s.code q W) = (s.step mode).code q W := by
  by_cases hIndex : s.curr < U
  · let next := s.call mode hIndex
    let «prefix» := s.call_prefix mode hIndex
    have hSize := s.call_size mode hIndex
    have hCurr : s.curr + 1 ≤ W := by unfold Room at hRoom; omega
    have hOut : (writeRef next.ref).val ≤ W := by
      have h := fanin_lt_twice_size next.aig (writeRef next.ref)
        (by simpa [writeRef] using next.ref.hgate)
      change next.aig.decls.size ≤ s.aig.decls.size + 3 at hSize
      unfold Room at hRoom
      omega
    have hEntries : ∀ r ∈ vectorAddresses s.acc, r ≤ W := by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      have h := fanin_lt_twice_size s.aig (writeWord s.acc i) (s.acc.hrefs i.isLt)
      unfold Room at hRoom
      omega
    have hPush : push (vectorCode W s.acc) (writeRef next.ref).val =
        vectorCode W ((s.acc.cast «prefix».size_le).push next.ref) := by
      rw [vectorCode, push_encode W (vectorAddresses s.acc) (writeRef next.ref).val
        (by simpa using hCurr) hEntries hOut]
      simp [vectorCode]
    have hCall : (if mode then callIf (UniformAIG.encode W s.aig) (writeRef s.discr).val
        (writeRef (s.lhs.get s.curr hIndex)).val (writeRef (s.rhs.get s.curr hIndex)).val
        else callBEq (UniformAIG.encode W s.aig)
          (writeRef (s.lhs.get s.curr hIndex)).val (writeRef (s.rhs.get s.curr hIndex)).val) = entryCode W next := by
      unfold Room at hRoom
      have hEnough : K + 2 * (s.aig.decls.size + 8) ≤ W := by omega
      cases mode
      · exact callBEq_correct s.aig
          ⟨s.lhs.get s.curr hIndex, s.rhs.get s.curr hIndex⟩ (by omega)
      · exact callIf_correct s.aig
          ⟨s.discr, s.lhs.get s.curr hIndex, s.rhs.get s.curr hIndex⟩ hEnough
    have hStep : s.step mode =
        ⟨next.aig, s.curr + 1, Nat.succ_le_of_lt hIndex, s.discr.cast «prefix».size_le,
          s.lhs.cast «prefix».size_le, s.rhs.cast «prefix».size_le,
          (s.acc.cast «prefix».size_le).push next.ref⟩ := by
      unfold State.step
      rw [dif_pos hIndex]
    rw [hStep]
    unfold UniformBitblast.mapStep
    simp only [State.code, source_pack, index_pack, graph_pack, vector_pack,
      pairFst_pair, pairSnd_pair, hMatch.1, if_pos hIndex,
      hMatch.2.1, hMatch.2.2.1 ⟨s.curr, hIndex⟩, hMatch.2.2.2 ⟨s.curr, hIndex⟩]
    rw [hCall]
    simp only [resultWire_entryCode_ref, resultGraph_entryCode]
    rw [hPush]
  · have hStep : s.step mode = s := by unfold State.step; rw [dif_neg hIndex]
    rw [hStep]
    simp [UniformBitblast.mapStep, State.code, hMatch.1, hIndex]

/-- Unprotected literal iteration agrees with native iteration at every step. -/
theorem mapIterate_code (mode : Bool) (q : Word) (s : State K U)
    (hMatch : Matches q s) (hRoom : Room W s) (n : ℕ) :
    (UniformBitblast.mapStep mode)^[n] (s.code q W) = ((State.step mode)^[n] s).code q W := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mapStep_code mode q _
        (iterate_matches mode q s hMatch n) (iterate_room mode s hRoom n), Function.iterate_succ_apply']

/-- The native start state for the actual conditional/zip recursion. -/
def initial (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U) : State K U :=
  ⟨aig, 0, by omega, c, lhs, rhs, .emptyWithCapacity U⟩

def request (W : ℕ) (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U) : Word :=
  UniformVectorTable.request (UniformAIG.encode W aig) U (writeRef c).val (vectorAddresses lhs) (vectorAddresses rhs)

/-- Exact canonical request reads for the entire native loop. -/
theorem initial_matches (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    Matches (request W aig c lhs rhs) (initial aig c lhs rhs) := by
  have hFits : Fits W aig := fits_of_size aig (by omega) (by omega)
  have hRefs (v : AIG.RefVec aig U) : ∀ r ∈ vectorAddresses v, r ≤ W := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (fanin_lt_twice_size aig (writeWord v i) (v.hrefs i.isLt)).le.trans (by omega)
  have hRead := UniformVectorTable.request_reads aig hFits U (writeRef c).val (vectorAddresses lhs) (vectorAddresses rhs)
    (by simp) (by simp) (by omega)
    ((fanin_lt_twice_size aig (writeRef c) (by simpa [writeRef] using c.hgate)).le.trans (by omega))
    (hRefs lhs) (hRefs rhs)
  refine ⟨hRead.1, hRead.2.1, ?_, ?_⟩
  · intro i
    exact (hRead.2.2.1 i.val i.isLt).trans (vectorAddresses_get lhs i)
  · intro i
    exact (hRead.2.2.2 i.val i.isLt).trans (vectorAddresses_get rhs i)

theorem initial_code (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U) :
    UniformBitblast.mapInit (request W aig c lhs rhs) =
      (initial aig c lhs rhs).code (request W aig c lhs rhs) W := by
  have hGraph : pairFst (request W aig c lhs rhs) = UniformAIG.encode W aig := by
    simp [request, UniformVectorTable.request]
  have hWidth : width (UniformAIG.encode W aig) = W := by simp [UniformAIG.encode]
  simp [UniformBitblast.mapInit, UniformBitblast.emptyResult, UniformVectorTable.produce_eq,
    hGraph, hWidth, initial, State.code, vectorCode, vectorAddresses, UniformVectorTable.addresses,
    writeWord, AIG.RefVec.emptyWithCapacity]

/-- The canonical request itself contains a unary W header, so the native
state cap is polynomial in the actual input word length. -/
theorem width_le_request_length (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U) :
    W ≤ (request W aig c lhs rhs).length := by
  simp only [request, UniformVectorTable.request, pair_length, UniformAIG.encoded_length]
  omega

/-- The complete protected map loop is exactly the literal native Std
conditional/BEq-zip constructor, with no continuation or truncation premise. -/
theorem mapVector_native (mode : Bool) (aig : AIG (Fin K)) (c : AIG.Ref aig) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    UniformBitblast.mapVector mode (request W aig c lhs rhs) =
      if mode then runCode .word W (writeWord (AIG.RefVec.ite aig ⟨c, lhs, rhs⟩).vec,
          (AIG.RefVec.ite aig ⟨c, lhs, rhs⟩).aig)
      else runCode .word W (writeWord (AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkBEqCached).vec,
          (AIG.RefVec.zip aig ⟨lhs, rhs⟩ AIG.mkBEqCached).aig) := by
  let q := request W aig c lhs rhs
  let start := initial aig c lhs rhs
  have hMatches : Matches q start := initial_matches aig c lhs rhs hRoom
  have hNativeRoom : Room W start := by simpa [Room, start, initial] using hRoom
  have hCount : UniformVectorTable.requestWidth q = U := hMatches.1
  have hBounds : ∀ n ≤ UniformVectorTable.requestWidth q,
      ((UniformBitblast.mapStep mode)^[n] (UniformBitblast.mapInit q)).length ≤ cap q := by
    intro n hn
    rw [initial_code aig c lhs rhs, mapIterate_code mode q start hMatches hNativeRoom n]
    exact code_length_le_cap q _ (iterate_room mode start hNativeRoom n) (width_le_request_length aig c lhs rhs)
  rw [UniformBitblast.mapVector, UniformBoundedLoop.run_exact _ _ _ _ q hBounds,
    initial_code aig c lhs rhs, hCount, mapIterate_code mode q start hMatches hNativeRoom U]
  have hEnd : ((State.step mode)^[U] start).curr = U := by rw [iterate_curr]; simp [start, initial]
  rw [finish_code_at_end mode q _ hEnd, finish_iterate]
  cases mode <;> rfl

/-- Valid public raw words retain exactly their raw references when loaded
into the native vector, so cache construction sees identical addresses. -/
theorem readWord_addresses (aig : AIG (Fin K)) (a : AIGRawBuilder.Word U) (ha : validWord aig a) :
    vectorAddresses (readWord aig a) = UniformVectorTable.addresses a := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hiU : i < U := by simpa using hi
    simp [vectorAddresses, UniformVectorTable.addresses, writeWord, readWord,
      write_read_ref aig (a ⟨i, hiU⟩) (ha ⟨i, hiU⟩)]

/-- The actual conditional word algorithm meets the native backend contract
under a sharp linear node-room bound, also usable inside multiplication. -/
theorem select_correct_linear (aig : AIG (Fin K)) (c : Wire) (a b : AIGRawBuilder.Word U)
    (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W)
    (hc : validWire aig c) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.select (UniformVectorTable.request (UniformAIG.encode W aig) U c.val
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.wordConditional c a b aig) := by
  have h := mapVector_native (W := W) true aig (readRef aig c) (readWord aig a) (readWord aig b) hRoom
  simp only [request, readWord_addresses aig a ha, readWord_addresses aig b hb,
    write_read_ref aig c hc, if_true] at h
  exact h

/-- Public conditional backend entry, discharging the common coarse room. -/
theorem select_correct (aig : AIG (Fin K)) (c : Wire) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (hc : validWire aig c) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.select (UniformVectorTable.request (UniformAIG.encode W aig) U c.val
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.wordConditional c a b aig) := by
  apply select_correct_linear aig c a b _ hc ha hb
  unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
  nlinarith

end FairDivision.Optimization.UniformBitblastMapCorrectness
