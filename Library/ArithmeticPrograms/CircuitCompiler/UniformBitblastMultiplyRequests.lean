import ArithmeticPrograms.CircuitCompiler.UniformBitblastMultiplyNative

/-!
# Exact multiplier requests and productive rounds

All helper requests are literal instances of the shared producer. Their
fields are the native first conditional, constant-shifted addend, and
post-addition conditional, respectively. This connects actual all-word FP
algorithms to native graph/cache evolution with no assumed adapter.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.Optimization.UniformBitblastMultiplyRequests

open Std.Sat AIGRawBuilder UniformAIG UniformNatTable UniformCompilerTemplate
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastScalar UniformBitblastFrames UniformBitblastMapNative
open UniformBitblastMapCorrectness UniformBitblastKnownOrder
open UniformBitblastNotWiring UniformBitblastAddition UniformBitblastShiftWiring
open UniformBitblastMultiplyNative
open Complexity

abbrev Word := List Bool
variable {K U W : ℕ}

private theorem word_address {aig : AIG (Fin K)} (v : AIG.RefVec aig U) (i : Fin U) :
    (writeWord v i).val = (writeRef (v.get i.val i.isLt)).val := by
  simpa only [writeWord, AIG.RefVec.get, writeRef, fanin_mk_value] using
    fanin_value v.refs[i.val]

theorem range_map_addresses (v : (Fin U → ℕ)) (f : ℕ → ℕ)
    (h : ∀ i : Fin U, f i.val = v i) :
    (List.range U).map f = List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hiU : i < U := by simpa using hi
    simp [h ⟨i, hiU⟩]

theorem native_vector_get (aig : AIG (Fin K)) (v : AIG.RefVec aig U)
    (hU : U ≤ W) (hSize : 2 * aig.decls.size ≤ W) (i : Fin U) :
    UniformVectorTable.get (vectorCode W v) i.val = (writeRef (v.get i.val i.isLt)).val := by
  have hRefs : ∀ r ∈ UniformVectorTable.addresses (writeWord v), r ≤ W := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (fanin_lt_twice_size aig _ (v.hrefs j.isLt)).le.trans hSize
  simpa only [vectorCode, vectorAddresses, registerCode, word_address] using
    UniformCompilerTemplate.vectorCode_get (writeWord v) hU hRefs i

/-- Literal first-bit conditional, including its all-zero alternative. -/
theorem firstRequest_native (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hU : 0 < U) (hRoom : K + U + 2 * (aig.decls.size + 3 * U + 10) ≤ W) :
    UniformBitblast.mulFirstRequest (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs) =
      UniformVectorTable.request (UniformAIG.encode W aig) U
        (writeRef (rhs.get 0 hU)).val (vectorAddresses lhs)
        (vectorAddresses (blastConst aig (0 : BitVec U))) := by
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  change UniformBitblast.mulFirstRequest q = _
  have hRead := initial_matches aig (aig.mkConstCached false) lhs rhs hRoom
  have hGraph : pairFst q = UniformAIG.encode W aig := by
    simp [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request]
  have hCondition : UniformVectorTable.right q 0 = (writeRef (rhs.get 0 hU)).val :=
    hRead.2.2.2 ⟨0, hU⟩
  have hWidth : UniformVectorTable.requestWidth q = U := hRead.1
  have hLeft (i : Fin U) : UniformVectorTable.left q i.val = (writeWord lhs i).val := by
    simpa only [word_address, initial] using hRead.2.2.1 i
  rw [UniformBitblast.mulFirstRequest, produceRequest_eq]
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hGraph, hWidth, hCondition]
  congr 1
  · exact range_map_addresses (fun i => (writeWord lhs i).val) (UniformVectorTable.left q) hLeft
  · exact range_map_addresses (fun i => (writeWord (blastConst aig (0 : BitVec U)) i).val)
      (fun _ => 0) (fun i => by simpa using (constant_word_address aig 0 i).symm)

/-- The addition request contains the actual shifted lhs wires and saved
accumulator; the shift's full graph equals the old graph. -/
theorem addRequest_native (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.mulAddRequest (s.code q W) =
      UniformVectorTable.request (UniformAIG.encode W s.shifted.aig) U 0
        (vectorAddresses (s.acc.cast s.shiftLE)) (vectorAddresses s.shifted.vec) := by
  rw [UniformBitblast.mulAddRequest, produceRequest_eq]
  simp only [UniformBitblastMultiplyNative.State.code, source_pack, graph_pack, vector_pack,
    index_pack, pairFst_pair, pairSnd_pair, List.length_replicate, hMatch.1]
  have hGraph : UniformAIG.encode W s.shifted.aig = UniformAIG.encode W s.aig :=
    congrArg (UniformAIG.encode W) (shift_graph s.aig s.lhs s.curr)
  rw [hGraph]
  congr 1
  · exact range_map_addresses (fun i => (writeWord (s.acc.cast s.shiftLE) i).val) _ (by
      intro i
      simpa only [word_address, AIG.RefVec.get_cast, UniformBitblastMapNative.writeRef_cast] using
        native_vector_get s.aig s.acc (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
          (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega) i)
  · exact range_map_addresses (fun i => (writeWord s.shifted.vec i).val) _ (by
      intro i
      by_cases hd : i.val < s.curr
      · simpa [UniformBitblastMultiplyNative.State.shifted, word_address, hd] using
          (shift_address s.aig s.lhs s.curr i).symm
      · have hj : i.val - s.curr < U := by omega
        simp only [hd, if_false, hMatch.2.1 ⟨i.val - s.curr, hj⟩]
        simpa [UniformBitblastMultiplyNative.State.shifted, word_address, hd] using
          (shift_address s.aig s.lhs s.curr i).symm)

/-- Exact optimized addition called during this multiplication round. -/
theorem added_native (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.mulAdded (s.code q W) =
      runCode .word W (writeWord s.added.vec, s.added.aig) := by
  rw [UniformBitblast.mulAdded, Function.comp_apply, addRequest_native q s hMatch hRoom]
  have hAdd := add_correct_linear (W := W) s.shifted.aig
    (writeWord (s.acc.cast s.shiftLE)) (writeWord s.shifted.vec)
    (by have hS := shifted_size s; unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
    (valid_write_word _) (valid_write_word _)
  have hInput : (⟨readWord s.shifted.aig (writeWord (s.acc.cast s.shiftLE)),
      readWord s.shifted.aig (writeWord s.shifted.vec)⟩ : AIG.BinaryRefVec s.shifted.aig U) =
      ⟨s.acc.cast s.shiftLE, s.shifted.vec⟩ := by rw [read_write_vector, read_write_vector]
  have hNative := congrArg (fun input : AIG.BinaryRefVec s.shifted.aig U =>
    let entry := blastAdd s.shifted.aig input
    (writeWord entry.vec, entry.aig)) hInput
  exact hAdd.trans (congrArg (fun result => runCode .word W result) hNative)

/-- Actual post-addition condition, added word and old accumulator. -/
theorem selectRequest_native (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (h : s.curr < U) (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.mulSelectRequest (s.code q W) =
      UniformVectorTable.request (UniformAIG.encode W s.added.aig) U
        (writeRef (((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h)).val
        (vectorAddresses s.added.vec) (vectorAddresses ((s.acc.cast s.shiftLE).cast s.addLE)) := by
  let z := s.code q W
  let old := (s.acc.cast s.shiftLE).cast s.addLE
  change UniformBitblast.mulSelectRequest z =
    UniformVectorTable.request (UniformAIG.encode W s.added.aig) U
      (writeRef (((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h)).val
      (vectorAddresses s.added.vec) (vectorAddresses old)
  have hAddedCode : UniformBitblast.mulAdded z =
      pair (vectorCode W s.added.vec) (UniformAIG.encode W s.added.aig) :=
    added_native q s hMatch hRoom
  have hSource : source z = q := by simp only [z, UniformBitblastMultiplyNative.State.code, source_pack]
  have hIndex : index z = s.curr := by simp only [z, UniformBitblastMultiplyNative.State.code, index_pack]
  have hWidth : UniformVectorTable.requestWidth (source z) = U := by rw [hSource, hMatch.1]
  have hOld : vector z = vectorCode W s.acc := by
    simp only [z, UniformBitblastMultiplyNative.State.code, vector_pack, pairFst_pair]
  have hCondition : UniformVectorTable.right (source z) (index z) =
      (writeRef (((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h)).val := by
    rw [hSource, hIndex]
    simpa only [AIG.RefVec.get_cast, UniformBitblastMapNative.writeRef_cast] using hMatch.2.2 ⟨s.curr, h⟩
  have hSize := added_size s
  have hLeft : (List.range U).map (UniformVectorTable.get (vectorCode W s.added.vec)) =
      vectorAddresses s.added.vec := by
    apply range_map_addresses
    intro i
    simpa only [word_address] using native_vector_get s.added.aig s.added.vec
      (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
      (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega) i
  have hRight : (List.range U).map (UniformVectorTable.get (vectorCode W s.acc)) =
      vectorAddresses old := by
    apply range_map_addresses
    intro i
    simpa only [old, word_address, AIG.RefVec.get_cast, UniformBitblastMapNative.writeRef_cast] using
      native_vector_get s.aig s.acc (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
        (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega) i
  rw [UniformBitblast.mulSelectRequest, produceRequest_eq]
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
    hAddedCode, hWidth, hCondition, hOld, hLeft, hRight]

/-- Productive multiplication round, including its exact final cache. -/
theorem selected_native (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (h : s.curr < U) (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.select (UniformBitblast.mulSelectRequest (s.code q W)) =
      runCode .word W (writeWord (s.selected h).vec, (s.selected h).aig) := by
  rw [selectRequest_native q s h hMatch hRoom]
  have hSize := added_size s
  have hSelect := select_correct_linear (W := W) s.added.aig
    (writeRef (((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h))
    (writeWord s.added.vec) (writeWord ((s.acc.cast s.shiftLE).cast s.addLE))
    (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
    (valid_write_ref _) (valid_write_word _) (valid_write_word _)
  let condition := ((s.rhs.cast s.shiftLE).cast s.addLE).get s.curr h
  let old := (s.acc.cast s.shiftLE).cast s.addLE
  have hInput : (⟨readRef s.added.aig (writeRef condition), readWord s.added.aig (writeWord s.added.vec),
      readWord s.added.aig (writeWord old)⟩ : AIG.RefVec.IfInput s.added.aig U) =
      ⟨condition, s.added.vec, old⟩ := by rw [read_write_ref, read_write_vector, read_write_vector]
  have hNative := congrArg (fun input : AIG.RefVec.IfInput s.added.aig U =>
    let entry := AIG.RefVec.ite s.added.aig input
    (writeWord entry.vec, entry.aig)) hInput
  exact hSelect.trans (congrArg (fun result => runCode .word W result) hNative)

/-- Native known-false skip and all physical productive calls agree. -/
theorem mulStep_code (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (hMatch : Matches q s) (hRoom : Room W s) :
    UniformBitblast.mulStep (s.code q W) = s.step.code q W := by
  have hFits := fits_of_size (W := W) s.aig (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
    (by unfold UniformBitblastMultiplyNative.Room at hRoom; omega)
  have hSource : source (s.code q W) = q := by simp only [UniformBitblastMultiplyNative.State.code, source_pack]
  have hIndex : index (s.code q W) = s.curr := by simp only [UniformBitblastMultiplyNative.State.code, index_pack]
  have hValue : value (s.code q W) = pair (vectorCode W s.acc) (UniformAIG.encode W s.aig) := by
    simp only [UniformBitblastMultiplyNative.State.code, value_pack]
  have hGraph : UniformBitblastFrames.graph (s.code q W) = UniformAIG.encode W s.aig := by
    simp only [UniformBitblastFrames.graph, hValue, pairSnd_pair]
  by_cases h : s.curr < U
  · have hLoop : index (s.code q W) < UniformVectorTable.requestWidth (source (s.code q W)) := by
      rwa [hSource, hIndex, hMatch.1]
    have hKnown : IsConstant (UniformBitblastFrames.graph (s.code q W))
        (UniformVectorTable.right (source (s.code q W)) (index (s.code q W))) false ↔
        s.aig.isConstant (s.rhs.get s.curr h) false = true := by
      rw [hGraph, hSource, hIndex, hMatch.2.2 ⟨s.curr, h⟩]
      exact isConstant_correct s.aig (s.rhs.get s.curr h) false hFits
    rw [UniformBitblast.mulStep, if_pos hLoop]
    by_cases hFalse : s.aig.isConstant (s.rhs.get s.curr h) false = true
    · rw [if_pos (hKnown.mpr hFalse), hSource, hIndex, hValue]
      rw [UniformBitblastMultiplyNative.State.step, dite_eq_left h, if_pos hFalse]
      rfl
    · rw [if_neg (fun h' => hFalse (hKnown.mp h')), hSource, hIndex, selected_native q s h hMatch hRoom]
      rw [UniformBitblastMultiplyNative.State.step, dite_eq_left h, if_neg hFalse]
      rfl
  · have hLoop : ¬index (s.code q W) < UniformVectorTable.requestWidth (source (s.code q W)) := by
      rwa [hIndex, hSource, hMatch.1]
    rw [UniformBitblast.mulStep, if_neg hLoop, UniformBitblastMultiplyNative.State.step, dite_eq_right h]

theorem mulIterate_code (q : Word) (s : UniformBitblastMultiplyNative.State K U)
    (hMatch : Matches q s) (hRoom : Room W s) (n : ℕ) :
    UniformBitblast.mulStep^[n] (s.code q W) = (UniformBitblastMultiplyNative.State.step^[n] s).code q W := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, mulStep_code q _ (iterate_matches q s hMatch n)
        (iterate_room s hRoom n), Function.iterate_succ_apply']

end FairDivision.Optimization.UniformBitblastMultiplyRequests
