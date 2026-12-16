import SantaClaus.Applications.MakespanBounds
import SantaClaus.Appendix.SlotWords
import SantaClaus.Appendix.RowWords

/-! Verify the cost of a returned assignment by testing the exact load on
every machine. The comparison uses the binary parameter as a multiplier. -/
noncomputable section
namespace SantaClaus.ScheduleCheck
open Complexity FairDivision.Optimization UniformLaxProgramFP SlotWords
open scoped Classical

def matrix (w : Word) := fieldAt (fieldAt (frameBody w) 0) 2
def machines (w : Word) := packedCount (fieldAt (matrix w) 0)
def scale (w : Word) := wordAsInteger (fieldAt (frameBody w) 1)
def jobs (w : Word) := packedCount (frameRest (pairFst w))

def cell (w : Word) :=
  fieldAt (fieldAt (matrix (pairFst (pairFst w))) (pairSnd w).length)
    (pairSnd (pairFst w)).length

def piece (w : Word) :=
  let z := pairFst (pairFst w)
  let m := cappedNat (fieldAt (frameRest z) (pairSnd w).length) (machines z)
  if m = (pairSnd (pairFst w)).length ∧ (cell w)[0]?.getD false = true
  then (cell w).drop 1 else ratBits 0

def accepts (w : Word) : Prop :=
  let a := scale (pairFst w)
  ratLE (ratOp .mul (sumWords jobs piece w) a)
    (ratOp .sub (ratOp .mul (ratBits 2) a) (ratBits 1))

def test (w : Word) : Prop := ∀ i < machines w, accepts (child w i)

set_option maxHeartbeats 1200000 in
-- uses: sumWords_fp packedCount_fp ratOp_fp ratLE_fp wordAsInteger_fp
theorem test_fp : FPPred test := by
  have fst := Cobham.fstBlock_mem_FP
  have twice := mem_FP_comp fst fst
  have zero := UnaryFn.const 0
  have hm : matrix ∈ FP :=
    fieldAt_fp (fieldAt_fp frameBody_fp zero) (UnaryFn.const 2)
  have hs : UnaryFn machines := packedCount_fp.comp (fieldAt_fp hm zero)
  have hz : scale ∈ FP :=
    mem_FP_comp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) wordAsInteger_fp
  have hj : UnaryFn jobs := packedCount_fp.comp (mem_FP_comp fst frameRest_fp)
  have cm := mem_FP_comp twice hm
  have cin := fieldAt_fp cm UnaryFn.index
  have hc : cell ∈ FP := fieldAt_fp cin UnaryFn.index.lift
  have mk := cappedNat_fp
    (fieldAt_fp (mem_FP_comp twice frameRest_fp) UnaryFn.index) (hs.comp twice)
  have hp : piece ∈ FP :=
    ((FPPred.eq mk UnaryFn.index.lift).and (FPPred.getBit hc zero)).ite_mem_FP
      (drop_mem_FP hc (UnaryFn.const 1)) (constFn_mem_FP (ratBits 0))
  have a := mem_FP_comp fst hz
  have accept : FPPred accepts :=
    ratLE_fp (ratOp_fp .mul (sumWords_fp hj hp) a)
      (ratOp_fp .sub (ratOp_fp .mul (constFn_mem_FP (ratBits 2)) a) (constFn_mem_FP (ratBits 1)))
  exact FPPred.forall_lt hs accept

-- uses: sumWords_exact packedCount_pack schedTest_iff ratOp_exact ratLE_exact wordAsInteger_natBits frame_split
theorem test_exact (s : ScheduleInput) (a : Schedule s) (A : ℕ) (hs : twoTimes s) (ha : 0 < A) :
    test (frame (pack [schedBits s,natBits A]) ++ schedOut s a) ↔
      schedTest (makespan s a) A = true := by
  let w := frame (pack [schedBits s,natBits A]) ++ schedOut s a
  let time (j : Fin s.jobs) (i : Fin s.m) := match s.duration j i with
    | none => [false]
    | some p => true :: ratBits p
  have body : frameBody w = pack [schedBits s,natBits A] := (frame_split _ _).1
  have rest : frameRest w = schedOut s a := (frame_split _ _).2
  have mat : matrix w = tab (fun j => tab (time j)) := by
    rw [matrix,body,fieldAt_pack _ 0 (by simp)]
    change fieldAt (schedBits s) 2 = _
    rw [schedBits,fieldAt_pack _ 2 (by simp)]
    rfl
  have number : scale w = ratBits A := by
    rw [scale,body,fieldAt_pack _ 1 (by simp)]
    exact wordAsInteger_natBits A
  obtain ⟨_,_,_,⟨_,j₀,_⟩,_⟩ := hs.1
  have m : machines w = s.m := by
    let j : Fin s.jobs := ⟨0,Nat.zero_lt_of_lt j₀.isLt⟩
    rw [machines,mat,fieldAt_tab _ j,tab,packedCount_pack,List.length_ofFn]
  have exactLoad (i : Fin s.m) :
      sumWords jobs piece (child w i) = ratBits (load s a i) := by
    unfold load
    apply sumWords_exact
    · rw [jobs,child,pairFst_pair,rest,schedOut,tab,packedCount_pack,List.length_ofFn]
    intro j
    have hj : fieldAt (frameRest w) j = natBits (a j).val := by
      rw [rest,schedOut,fieldAt_tab _ j]
    have val : cell (child (child w i) j) = time j i := by
      simp only [cell,child,pairFst_pair,pairSnd_pair,List.length_replicate,mat]
      rw [fieldAt_tab _ j,fieldAt_tab _ i]
    rw [piece]
    simp only [val]
    simp only [child,pairFst_pair,pairSnd_pair,List.length_replicate,hj,m,
      cappedNat_bits (a j).isLt.le, ← Fin.ext_iff]
    unfold time
    cases h : s.duration j i <;> by_cases he : a j = i <;> simp [he]
  have pos : 0 < (A:ℚ) := by exact_mod_cast ha
  have threshold : 2 - 1/(A:ℚ) = (2*A-1)/(A:ℚ) := by field_simp
  have ok (i : Fin s.m) : accepts (child w i) ↔ load s a i ≤ 2 - 1/(A:ℚ) := by
    unfold accepts
    dsimp only
    rw [exactLoad,child,pairFst_pair,number,ratOp_exact,ratOp_exact,ratOp_exact,ratLE_exact,
      threshold,le_div_iff₀ pos]
    rfl
  change test w ↔ _
  rw [test,m,schedTest_iff _ ha,makespan,Finset.max'_le_iff]
  constructor
  · intro h t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hl : (1:ℚ) ≤ A := by exact_mod_cast ha
      rw [threshold,le_div_iff₀ pos]
      linarith
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (ok i).mp (h _ i.isLt)
  · intro h i hi
    exact (ok ⟨i,hi⟩).mpr (h _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (load s a) (Finset.mem_univ (⟨i,hi⟩ : Fin s.m)))))

end SantaClaus.ScheduleCheck
