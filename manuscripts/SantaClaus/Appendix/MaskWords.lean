import Algorithms.SC.WordOps
import SantaClaus.Hardness.ScanControl
import SantaClaus.Appendix.SymmetryLaw
import SantaClaus.Appendix.GridSearch

/-! Bit masks, framed tables and dimensions shared by the two sampling phases. -/
noncomputable section
namespace SantaClaus
open Complexity FairDivision.Optimization UniformLaxProgramFP
open scoped Classical

def emitList (n : ℕ) (f : ℕ → Word) : Word := (List.range n).flatMap f

def emitTable (n : ℕ) (f : ℕ → Word) := emitList n fun i => frame (f i)

def tableSet (tab : Word) (i : ℕ) (v : Word) :=
  emitTable (packedCount tab) fun k => if k = i then v else fieldAt tab k

def maskBoth (u v : Word) := emitList u.length fun i =>
  if u[i]?.getD false = true ∧ v[i]?.getD false = true then [true] else [false]

def maskAny (w : Word) := ∃ i < w.length, w[i]?.getD false = true

def constantMask (n : ℕ) (b : Bool) := emitList n fun _ => [b]

theorem emitList_fp {n : Word → ℕ} {f : Word → ℕ → Word} (hn : UnaryFn n)
    (hf : (fun w => f (pairFst w) (pairSnd w).length) ∈ FP) :
    (fun w => emitList (n w) (f w)) ∈ FP := by
  refine mem_FP_of_eq (emit_fp hn hf) ?_
  intro z
  simp only [emitList,emit,child,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem emitTable_fp {n : Word → ℕ} {f : Word → ℕ → Word} (hn : UnaryFn n)
    (hf : (fun w => f (pairFst w) (pairSnd w).length) ∈ FP) :
    (fun w => emitTable (n w) (f w)) ∈ FP := by
  refine mem_FP_of_eq (emit_fp hn (frame_fp hf)) ?_
  intro z
  simp only [emitTable,emitList,emit,child,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem emitList_fin {n : ℕ} (f : ℕ → Word) :
    emitList n f = (List.finRange n).flatMap fun i => f i.val := by
  have he : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [emitList,he,List.flatMap_map]

theorem emitTable_exact {n : ℕ} (f : ℕ → Word) (g : Fin n → Word) (h : ∀ i, f i.val = g i) :
    emitTable n f = tab g := by
  have he := emit_frames (fun _ => n) (fun z => f (pairSnd z).length) [] g rfl
    (fun i => by simpa [child] using h i)
  simpa [emitTable,emitList,emit,child] using he

-- uses: emitTable_fp
theorem tableSet_fp {w v : Word → Word} {i : Word → ℕ}
    (hw : w ∈ FP) (hi : UnaryFn i) (hv : v ∈ FP) :
    (fun z => tableSet (w z) (i z) (v z)) ∈ FP := by
  unfold tableSet
  apply emitTable_fp (packedCount_fp.comp hw)
  exact (FPPred.eq UnaryFn.index hi.lift).ite_mem_FP (mem_FP_comp pairFst_mem_FP hv)
    (fieldAt_fp (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index)

-- uses: emitTable_exact
theorem tableSet_tab {n : ℕ} (f : Fin n → Word) (i : Fin n) (v : Word) :
    tableSet (tab f) i.val v = tab (Function.update f i v) := by
  have hn : packedCount (tab f) = n := by rw [tab,packedCount_pack,List.length_ofFn]
  rw [tableSet,hn]
  apply emitTable_exact
  intro j
  rw [fieldAt_tab]
  by_cases he : j = i
  · simp [he]
  · simp [Function.update_of_ne he,show j.val ≠ i.val from fun h => he (Fin.ext h)]

-- uses: emitList_fp
theorem maskBoth_fp {u v : Word → Word} (hu : u ∈ FP) (hv : v ∈ FP) :
    (fun z => maskBoth (u z) (v z)) ∈ FP := by
  unfold maskBoth
  apply emitList_fp (UnaryFn.length hu)
  exact ((FPPred.getBit (mem_FP_comp pairFst_mem_FP hu) UnaryFn.index).and
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP hv) UnaryFn.index)).ite_mem_FP
      (constFn_mem_FP _) (constFn_mem_FP _)

-- uses: emitList_fin
theorem maskBoth_bits {m : ℕ} (S T : Finset (Fin m)) :
    maskBoth (bundleBits S) (bundleBits T) = bundleBits (S ∩ T) := by
  rw [maskBoth,show (bundleBits S).length = m by simp [bundleBits],emitList_fin]
  conv_rhs => rw [bundleBits,List.ofFn_eq_map,←List.flatMap_singleton' ((List.finRange _).map _),List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [bundleBits,hs,ht]

theorem maskAny_fp {w : Word → Word} (hw : w ∈ FP) : FPPred fun z => maskAny (w z) := by
  have h := FPPred.exists_lt (UnaryFn.length hw)
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index)
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate] at h
  exact h

theorem maskAny_bits {m : ℕ} (S : Finset (Fin m)) :
    maskAny (bundleBits S) ↔ S ≠ ∅ := by
  rw [maskAny,Finset.nonempty_iff_ne_empty.symm]
  constructor
  · rintro ⟨i,hi,h⟩
    have hi' : i < m := by simpa [bundleBits] using hi
    exact ⟨⟨i,hi'⟩,by simpa [bundleBits,List.getElem?_ofFn,hi'] using h⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,by simp [bundleBits],by simp [bundleBits,hi]⟩

-- uses: emitList_fp
theorem constantMask_fp {n : Word → ℕ} (b : Bool) (hn : UnaryFn n) :
    (fun z => constantMask (n z) b) ∈ FP := by
  exact emitList_fp (f := fun _ _ => [b]) hn (constFn_mem_FP _)

-- uses: emitList_fin
theorem constantMask_bits (m : ℕ) (b : Bool) :
    constantMask m b = bundleBits (if b then Finset.univ else (∅ : Finset (Fin m))) := by
  rw [constantMask,emitList_fin]
  conv_rhs => rw [bundleBits,List.ofFn_eq_map,←List.flatMap_singleton' ((List.finRange _).map _),List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases b <;> simp

theorem requestDimensions {I : Inst} (D : RequestLaw I) :
    Capped.agentsField (requestLawBits I D) = I.n ∧
    Capped.goodsField (requestLawBits I D) = I.m ∧
    I.m+1 ≤ (requestLawBits I D).length+1 ∧ I.n+1 ≤ (requestLawBits I D).length+1 := by
  have he : fieldAt (requestLawBits I D) 0 = fieldAt (Capped.queryWord I 0) 0 := by
    rw [requestLawBits,Capped.queryWord,fieldAt_pack _ _ (by simp),fieldAt_pack _ _ (by simp)]
    rfl
  have ha := Capped.access I 0
  have hd := Capped.dimensions I
  have hl : bits I + 1 ≤ (requestLawBits I D).length := by
    simp only [requestLawBits,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil,bits]
    omega
  refine ⟨?_,?_,by omega,by omega⟩
  · unfold Capped.agentsField
    rw [he]
    exact ha.1
  · unfold Capped.goodsField
    rw [he]
    exact ha.2.1

end SantaClaus
