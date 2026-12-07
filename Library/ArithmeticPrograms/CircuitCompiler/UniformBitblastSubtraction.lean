import ArithmeticPrograms.CircuitCompiler.UniformBitblastComparison

/-!
# Exact native subtraction by complement, increment, and addition

The two source requests are identified with Std's literal blastNeg and
blastSub inputs. Each uses the sharp linear addition envelope; applying
the coarse quadratic primitive bound separately would waste the reserved
room needed by the second addition.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace FairDivision.Optimization.UniformBitblastSubtraction

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable UniformCompilerTemplate
open Std.Tactic.BVDecide.BVExpr.bitblast
open UniformBitblastFrames UniformBitblastMapNative UniformBitblastMapCorrectness
open UniformBitblastKnownOrder UniformBitblastNotWiring UniformBitblastAddition

abbrev Word := List Bool
variable {K U W : ℕ}

theorem negRequest_native (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 24 * U + 24) ≤ W) :
    UniformBitblast.negRequest (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs) =
      UniformVectorTable.request (UniformAIG.encode W (blastNot aig rhs).aig) U 0
        (UniformVectorTable.addresses (writeWord (blastNot aig rhs).vec))
        (UniformVectorTable.addresses (writeWord (blastConst (blastNot aig rhs).aig (1 : BitVec U)))) := by
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  have hRead := initial_matches (W := W) aig (aig.mkConstCached false) lhs rhs (by omega)
  have hGraph : pairFst q = UniformAIG.encode W aig := by
    simp only [q, UniformBitblastMapCorrectness.request, UniformVectorTable.request, pairFst_pair]
  change UniformBitblast.negRequest q = _
  rw [UniformBitblast.negRequest, produceRequest_eq]
  simp only [show UniformVectorTable.requestWidth q = U from hRead.1,
    blastNot_graph, hGraph, pairFst_pair, pairSnd_pair, List.length_replicate]
  congr 1
  · apply List.ext_getElem
    · simp [UniformVectorTable.addresses]
    · intro i hi hj
      have hiU : i < U := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [show UniformVectorTable.right q i = (writeRef (rhs.get i hiU)).val from
        hRead.2.2.2 ⟨i, hiU⟩]
      rw [← List.getD_eq_getElem _ 0 hj]
      exact (blastNot_address aig rhs ⟨i, hiU⟩).symm.trans
        (vectorAddresses_get (blastNot aig rhs).vec ⟨i, hiU⟩).symm
  · apply List.ext_getElem
    · simp [UniformVectorTable.addresses]
    · intro i hi hj
      have hiU : i < U := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, UniformVectorTable.addresses, List.getElem_ofFn]
      change (if i = 0 then 1 else 0) =
        (writeWord (blastConst (blastNot aig rhs).aig (BitVec.ofNat U 1)) ⟨i, hiU⟩).val
      rw [constant_word_address (blastNot aig rhs).aig 1 ⟨i, hiU⟩]
      by_cases hi0 : i = 0
      · subst i; simp
      · have hTwo : 2 ≤ 2 ^ i := Nat.one_lt_two_pow (by omega)
        simp [hi0, Nat.div_eq_of_lt (by omega : 1 < 2 ^ i)]

theorem negResult_native (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 24 * U + 24) ≤ W) :
    UniformBitblast.negResult (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs) =
      runCode .word W (writeWord (blastNeg aig rhs).vec, (blastNeg aig rhs).aig) := by
  rw [UniformBitblast.negResult, Function.comp_apply, negRequest_native aig lhs rhs hRoom]
  let negated := blastNot aig rhs
  let one := blastConst negated.aig (1 : BitVec U)
  have hAdd := add_correct_linear (W := W) negated.aig (writeWord negated.vec) (writeWord one)
    (by rw [show negated.aig = aig from blastNot_graph aig rhs] <;> omega)
    (valid_write_word _) (valid_write_word _)
  refine hAdd.trans (congrArg (runCode (U := U) .word W) ?_)
  have hNot := read_write_vector negated.aig negated.vec
  have hOne := read_write_vector negated.aig one
  simp only [AIGRawBuilder.add, binaryWord]
  rw [hNot, hOne]
  rfl

set_option maxHeartbeats 3000000 in
/-- The original lhs is retained while the literal negative rhs vector and
its actual enlarged cache are read from the first addition's result. -/
theorem subRequest_native (aig : AIG (Fin K)) (lhs rhs : AIG.RefVec aig U)
    (hRoom : K + U + 2 * (aig.decls.size + 24 * U + 24) ≤ W) :
    UniformBitblast.subRequest (UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs) =
      UniformVectorTable.request (UniformAIG.encode W (blastNeg aig rhs).aig) U 0
        (UniformVectorTable.addresses (writeWord (lhs.cast
          (AIG.LawfulVecOperator.le_size (f := blastNeg) aig rhs))))
        (UniformVectorTable.addresses (writeWord (blastNeg aig rhs).vec)) := by
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  have hRead := initial_matches (W := W) aig (aig.mkConstCached false) lhs rhs (by omega)
  let negated := blastNeg aig rhs
  have hNeg : UniformBitblast.negResult q = runCode .word W (writeWord negated.vec, negated.aig) :=
    negResult_native aig lhs rhs hRoom
  have hGraph : pairSnd (UniformBitblast.negResult q) = UniformAIG.encode W negated.aig := by
    rw [hNeg]
    exact pairSnd_pair _ _
  have hVector : pairFst (UniformBitblast.negResult q) = registerCode .word W (writeWord negated.vec) := by
    rw [hNeg]
    exact pairFst_pair _ _
  have hSize : negated.aig.decls.size ≤ aig.decls.size + 12 * U := StdBitblastVectorBounds.neg_size aig rhs
  have hAddressRoom : 2 * negated.aig.decls.size ≤ W := by omega
  have hFits : ∀ r ∈ vectorAddresses negated.vec, r ≤ W := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (fanin_lt_twice_size negated.aig _ (negated.vec.hrefs i.isLt)).le.trans hAddressRoom
  change UniformBitblast.subRequest q = _
  rw [UniformBitblast.subRequest, produceRequest_eq]
  simp only [show UniformVectorTable.requestWidth q = U from hRead.1,
    Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, hGraph, hVector]
  refine congrArg₂ (UniformVectorTable.request (UniformAIG.encode W negated.aig) U 0) ?_ ?_
  · apply List.ext_getElem
    · simp [UniformVectorTable.addresses]
    · intro i hi hj
      have hiU : i < U := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range]
      rw [← List.getD_eq_getElem _ 0 hj]
      refine (hRead.2.2.1 ⟨i, hiU⟩).trans ?_
      rw [show (UniformVectorTable.addresses (writeWord _)).getD i 0 = _ from
        vectorAddresses_get (lhs.cast (AIG.LawfulVecOperator.le_size (f := blastNeg) aig rhs)) ⟨i, hiU⟩]
      rfl
  · apply List.ext_getElem
    · simp [UniformVectorTable.addresses]
    · intro i hi hj
      have hiU : i < U := by simpa only [List.length_map, List.length_range] using hi
      simp only [List.getElem_map, List.getElem_range, UniformVectorTable.addresses, List.getElem_ofFn]
      exact UniformCompilerTemplate.vectorCode_get (writeWord (blastNeg aig rhs).vec)
        (by omega) hFits ⟨i, hiU⟩

theorem sub_correct_linear (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : K + U + 2 * (aig.decls.size + 24 * U + 24) ≤ W)
    (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.sub (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.sub a b aig) := by
  let lhs := readWord aig a
  let rhs := readWord aig b
  let next := blastNeg aig rhs
  let hle := AIG.LawfulVecOperator.le_size (f := blastNeg) aig rhs
  let q := UniformBitblastMapCorrectness.request W aig (aig.mkConstCached false) lhs rhs
  have hQ : q = UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b) := by
    simp [q, UniformBitblastMapCorrectness.request, lhs, rhs,
      readWord_addresses aig a ha, readWord_addresses aig b hb,
      AIG.mkConstCached, writeRef, fanin_mk_value]
  have hSize := StdBitblastVectorBounds.neg_size aig rhs
  rw [← hQ, UniformBitblast.sub, Function.comp_apply, subRequest_native aig lhs rhs hRoom]
  have hNextSize : next.aig.decls.size ≤ aig.decls.size + 12 * U := hSize
  have hAdd := add_correct_linear next.aig (writeWord (lhs.cast hle)) (writeWord next.vec)
    (W := W) (by omega) (valid_write_word _) (valid_write_word _)
  refine hAdd.trans (congrArg (runCode (U := U) .word W) ?_)
  have hLeft := read_write_vector next.aig (lhs.cast hle)
  have hRight := read_write_vector next.aig next.vec
  simp only [AIGRawBuilder.add, binaryWord]
  rw [hLeft, hRight]
  rfl

/-- Actual subtraction entry of the uniform compiler's word backend. -/
theorem sub_correct (aig : AIG (Fin K)) (a b : AIGRawBuilder.Word U)
    (hRoom : PrimitiveRoom W aig U) (ha : validWord aig a) (hb : validWord aig b) :
    UniformBitblast.sub (UniformVectorTable.request (UniformAIG.encode W aig) U 0
      (UniformVectorTable.addresses a) (UniformVectorTable.addresses b)) =
        runCode .word W (AIGRawBuilder.sub a b aig) := by
  apply sub_correct_linear aig a b _ ha hb
  unfold PrimitiveRoom AIGExpression.primitiveBudget at hRoom
  nlinarith

end FairDivision.Optimization.UniformBitblastSubtraction
