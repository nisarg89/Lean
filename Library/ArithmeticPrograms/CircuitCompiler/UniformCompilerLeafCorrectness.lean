import ArithmeticPrograms.CircuitCompiler.UniformCompilerOperatorCorrectness

/-! Exact source/native agreement for atom loads and literal constants.
The literal-vector proof identifies actual upstream references, not just
truth values, so subsequent cache evolution is preserved exactly. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Std.Sat AIGRawBuilder AIGExpression UniformAIG UniformNatTable
open Std.Tactic.BVDecide.BVExpr.bitblast

variable {K U W : ℕ}

private theorem blastConst_go_ref (aig : AIG (Fin K)) (value : BitVec U)
    (curr : ℕ) (hcurr : curr ≤ U) (acc : AIG.RefVec aig curr)
    (i : ℕ) (hi : i < U) (hci : curr ≤ i) :
    (blastConst.go aig value curr acc hcurr).get i hi = aig.mkConstCached (value.getLsbD i) := by
  rw [blastConst.go]
  split
  next hlt =>
    by_cases heq : i = curr
    · subst i
      rw [blastConst.go_get]
      exact AIG.RefVec.get_push_ref_eq acc (aig.mkConstCached (value.getLsbD curr))
    · exact blastConst_go_ref aig value (curr + 1) (by omega)
        (acc.push (aig.mkConstCached (value.getLsbD curr))) i hi (by omega)
  next hstop => omega
termination_by U - curr

theorem constant_word_address (aig : AIG (Fin K)) (n : ℕ) (i : Fin U) :
    (writeWord (blastConst aig (BitVec.ofNat U n)) i).val =
      (decide (n / 2 ^ i.val % 2 = 1)).toNat := by
  have href := blastConst_go_ref aig (BitVec.ofNat U n) 0 (Nat.zero_le _) (.emptyWithCapacity U)
    i.val i.isLt (Nat.zero_le _)
  let word := blastConst aig (BitVec.ofNat U n)
  have hValid := valid_write_word word i
  have hRead : readRef aig (writeWord word i) = word.get i.val i.isLt := by
    unfold readRef
    rw [dif_pos hValid]
    rfl
  change (writeWord word i).val = _
  rw [← write_read_ref aig (writeWord word i) hValid, hRead]
  dsimp only [word]
  unfold blastConst
  rw [href]
  have hBit : (BitVec.ofNat U n).getLsbD i.val = decide (n / 2 ^ i.val % 2 = 1) := by
    simp only [BitVec.getLsbD_ofNat, decide_eq_true i.isLt, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
  simp only [writeRef, AIG.mkConstCached, fanin_mk_value, hBit, Nat.mul_zero, Nat.zero_add]

private theorem range_map_eq_ofFn (f : Fin U → ℕ) :
    (List.range U).map (fun i => if hi : i < U then f ⟨i, hi⟩ else 0) = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simp only [dif_pos (by simpa using hi)]

theorem atomWord_correct (a : Number) (aig : AIG (Fin K)) (data : Word)
    (hU : wordWidth data = U) :
    atomWord a (pair (UniformAIG.encode W aig) data) =
      runCode .word W (((Template.wordAtom a).native U data).compile aig) := by
  simp only [atomWord, UniformVectorTable.produce_eq, pairFst_pair, pairSnd_pair,
    UniformAIG.encode, UniformNatTable.width_encode, hU, Template.native,
    Expr.compile, runCode, registerCode]
  congr 2
  unfold UniformVectorTable.addresses
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      pairFst_pair, pairSnd_pair, List.length_replicate] <;> rfl

theorem literalWord_correct (n : Number) (aig : AIG (Fin K)) (data : Word)
    (hU : wordWidth data = U) :
    literalWord n (pair (UniformAIG.encode W aig) data) =
      runCode .word W (((Template.literalWord n).native U data).compile aig) := by
  simp only [literalWord, UniformVectorTable.produce_eq, pairFst_pair, pairSnd_pair,
    UniformAIG.encode, UniformNatTable.width_encode, hU, Template.native,
    Expr.compile, runCode, registerCode, wordConstant]
  congr 2
  unfold UniformVectorTable.addresses
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hiU : i < U := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      pairFst_pair, pairSnd_pair, List.length_replicate]
    rw [constant_word_address aig (n.value data) ⟨i, hiU⟩]
    have hBit : (Nat.toBitsLE U (n.value data)).getD i false =
        decide (n.value data / 2 ^ i % 2 = 1) := by
      rw [toBitsLE_eq_map_range]
      rw [List.getD_eq_getElem _ _ (by simpa using hiU), List.getElem_map, List.getElem_range]
    rw [hBit]
    cases decide (n.value data / 2 ^ i % 2 = 1) <;> rfl

theorem bitAtom_correct (a : Number) (aig : AIG (Fin K)) (data : Word) :
    bitResult (pair (UniformAIG.encode W aig) data) (slot data (a.value data)) =
      runCode (U := U) .bit W (((Template.bitAtom a).native U data).compile aig) := by
  simp [bitResult, Template.native, Expr.compile, runCode, registerCode] <;> rfl

theorem literalBit_correct (b : Bool) (aig : AIG (Fin K)) (data : Word) :
    bitResult (pair (UniformAIG.encode W aig) data) b.toNat =
      runCode .bit W (((Template.literalBit b).native U data).compile aig) := by
  simp [bitResult, Template.native, Expr.compile, constant, runCode, registerCode,
    writeRef, AIG.mkConstCached, fanin_mk_value]

end FairDivision.Optimization.UniformCompilerTemplate
