import Algorithms.SC.WordOps
import SantaClaus.Hardness.ScanControl
import ArithmeticPrograms.Rational.RationalWordFoldFP

/-! Binary transducer for a row of word-valued outcomes with rational weights. -/
noncomputable section
namespace SantaClaus
open Complexity FairDivision.Optimization UniformLaxProgramFP
open scoped Classical

def weightedRow (l : List (Word × ℚ)) :=
  pack (l.map fun x => pack [x.1, ratBits x.2])

def entryWeight (l : List (Word × ℚ)) (i : ℕ) : ℚ :=
  ((l[i]?).map Prod.snd).getD 0

def weightPrefix (l : List (Word × ℚ)) (r : ℕ) :=
  ∑ i ∈ Finset.range r, entryWeight l i

def wordAsInteger (w : Word) : Word := pack [[false],w,[true]]

def fieldWeight (w : Word) (i : ℕ) := fieldAt (fieldAt w i) 1

def rowFactor (z : Word) :=
  rationalFields (wordAsInteger (fieldAt (fieldWeight (pairFst z) (pairSnd z).length) 2))

def rowProduct (w : Word) :=
  recoverRat (RationalWordFoldFP.fold true packedCount rowFactor w)

def rowPartial (z : Word) :=
  recoverRat (RationalWordFoldFP.fold false (fun x => (pairSnd x).length + 1)
    (fun x => rationalFields (fieldWeight (pairFst (pairFst x)) (pairSnd x).length)) z)

def rowCut (w : Word) := fieldAt (ratOp .sub (rowProduct w) (ratBits 1)) 1

def rowIndex (w j : Word) :=
  (List.range (packedCount w)).findIdx fun i =>
    decide (¬ ratLE (ratOp .mul (rowProduct w) (rowPartial (child w i))) (wordAsInteger j))

def selectRowWord (w j : Word) := fieldAt (fieldAt w (rowIndex w j)) 0

theorem wordAsInteger_fp : wordAsInteger ∈ FP := by
  have h := Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
    (Cobham.appendFn_mem_FP (frame_fp id_mem_FP) (constFn_mem_FP (frame [true])))
  refine mem_FP_of_eq h (fun w => ?_)
  simp only [wordAsInteger,pack,List.flatMap_cons,List.flatMap_nil,List.append_nil,id_eq]

theorem wordAsInteger_natBits (j : ℕ) : wordAsInteger (natBits j) = ratBits j := by
  simp [wordAsInteger,ratBits,natBits,Nat.one_bits,not_lt.mpr (Nat.cast_nonneg j : (0:ℚ) ≤ j)]

theorem fieldWeight_fp {w : Word → Word} {i : Word → ℕ} (hw : w ∈ FP) (hi : UnaryFn i) :
    (fun z => fieldWeight (w z) (i z)) ∈ FP := by
  exact fieldAt_fp (fieldAt_fp hw hi) (UnaryFn.const 1)

theorem fieldWeight_exact (l : List (Word × ℚ)) (i : ℕ) (hi : i < l.length) :
    fieldWeight (weightedRow l) i = ratBits (entryWeight l i) := by
  unfold fieldWeight weightedRow
  rw [fieldAt_pack _ _ (by simpa using hi),List.getElem_map,fieldAt_pack _ _ (by simp)]
  simp [entryWeight,List.getElem?_eq_getElem hi]

theorem entryDen_product (l : List (Word × ℚ)) :
    (∏ i ∈ Finset.range l.length, (entryWeight l i).den) = (l.map fun x => x.2.den).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Finset.prod_range_succ',List.map_cons,List.prod_cons,← ih,mul_comm]
    simp [entryWeight]

set_option maxHeartbeats 650000 in
-- uses: wordAsInteger_fp fieldWeight_fp
theorem rowProduct_fp : rowProduct ∈ FP := by
  have hi := fieldWeight_fp pairFst_mem_FP UnaryFn.index
  have hf := fieldAt_fp hi (UnaryFn.const 2)
  have hb := mem_FP_comp hf wordAsInteger_fp
  have he := mem_FP_comp hb rationalFields_fp
  exact mem_FP_comp (RationalWordFoldFP.fold_fp true packedCount_fp he) recoverRat_fp

-- uses: fieldWeight_fp
theorem rowPartial_fp : rowPartial ∈ FP := by
  have he := mem_FP_comp (fieldWeight_fp
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) UnaryFn.index) rationalFields_fp
  exact mem_FP_comp (RationalWordFoldFP.fold_fp false
    (UnaryFn.index.add (UnaryFn.const 1)) he) recoverRat_fp

-- uses: fieldWeight_exact wordAsInteger_natBits entryDen_product
theorem rowProduct_exact (l : List (Word × ℚ)) :
    rowProduct (weightedRow l) = ratBits ((l.map fun x => x.2.den).prod : ℕ) := by
  have hn : packedCount (weightedRow l) = l.length := by
    rw [weightedRow,packedCount_pack,List.length_map]
  rw [rowProduct,RationalWordFoldFP.fold_exact true _ (fun i => ((entryWeight l i).den : ℚ)) ?_,
    recoverRat_rat,hn,← entryDen_product,Nat.cast_prod]
  · simp
  intro i hi
  rw [hn] at hi
  simp only [rowFactor,child,pairFst_pair,pairSnd_pair,List.length_replicate,
    fieldWeight_exact l i hi]
  have hf (q : ℚ) : fieldAt (ratBits q) 2 = natBits q.den := by
    rw [ratBits,fieldAt_pack _ _ (by simp)]
    rfl
  rw [hf,wordAsInteger_natBits,rationalFields_ratBits]

-- uses: fieldWeight_exact
theorem rowPartial_exact (l : List (Word × ℚ)) {i : ℕ} (hi : i < l.length) :
    rowPartial (child (weightedRow l) i) = ratBits (weightPrefix l (i+1)) := by
  have hn : (pairSnd (child (weightedRow l) i)).length = i := by simp [child]
  rw [rowPartial,RationalWordFoldFP.fold_exact false _ (entryWeight l) ?_,recoverRat_rat]
  · simp only [hn,weightPrefix,Bool.false_eq_true,ite_false]
  intro r hr
  have hr' : r < l.length := by simp only [hn] at hr; omega
  simp only [child,pairFst_pair,pairSnd_pair,List.length_replicate,fieldWeight_exact l r hr',
    rationalFields_ratBits]

-- uses: rowProduct_fp
theorem rowCut_fp : rowCut ∈ FP := by
  exact fieldAt_fp (ratOp_fp .sub rowProduct_fp (constFn_mem_FP (ratBits 1))) (UnaryFn.const 1)

-- uses: rowProduct_exact
theorem rowCut_exact (l : List (Word × ℚ)) (hd : 0 < (l.map fun x => x.2.den).prod) :
    rowCut (weightedRow l) = natBits ((l.map fun x => x.2.den).prod - 1) := by
  let d := (l.map fun x => x.2.den).prod
  have he : RationalWordOpsFP.Op.eval .sub d 1 = ((d - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hd,Nat.cast_one]
    rfl
  rw [rowCut,rowProduct_exact,ratOp_exact,he,ratBits,fieldAt_pack _ _ (by simp)]
  simp [d]

set_option maxHeartbeats 750000 in
-- uses: rowProduct_fp rowPartial_fp wordAsInteger_fp
theorem selectRowWord_fp {w j : Word → Word} (hw : w ∈ FP) (hj : j ∈ FP) :
    (fun z => selectRowWord (w z) (j z)) ∈ FP := by
  have hw' := mem_FP_comp pairFst_mem_FP hw
  have hj' := mem_FP_comp pairFst_mem_FP hj
  have hchild := mem_FP_pair hw' UnaryFn.index.mem_FP
  have hc := ratOp_fp .mul (mem_FP_comp hw' rowProduct_fp)
    (mem_FP_comp hchild rowPartial_fp)
  have hp := (ratLE_fp hc (mem_FP_comp hj' wordAsInteger_fp)).not
  have hr := (packedCount_fp.comp hw).find hp
  refine mem_FP_of_eq (fieldAt_fp (fieldAt_fp hw hr) (UnaryFn.const 0)) ?_
  intro z
  simp only [selectRowWord,rowIndex,Function.comp_apply,child,pairFst_pair,pairSnd_pair,List.length_replicate]
  congr! 10

-- uses: rowProduct_exact rowPartial_exact wordAsInteger_natBits
theorem selectRowWord_exact (l : List (Word × ℚ)) {i j d : ℕ} (hi : i < l.length)
    (hd : (l.map fun x => x.2.den).prod = d)
    (hu : (j : ℚ) < d * weightPrefix l (i+1))
    (hl : ∀ r < i, d * weightPrefix l (r+1) ≤ (j : ℚ)) :
    selectRowWord (weightedRow l) (natBits j) = l[i].1 := by
  let p := fun r => decide (¬ ratLE
    (ratOp .mul (rowProduct (weightedRow l)) (rowPartial (child (weightedRow l) r)))
    (wordAsInteger (natBits j)))
  have hc (r : ℕ) (hr : r < l.length) :
      p r = true ↔ (j : ℚ) < d * weightPrefix l (r+1) := by
    simp only [p,decide_eq_true_eq,rowProduct_exact,hd,rowPartial_exact l hr,
      wordAsInteger_natBits,ratOp_exact,ratLE_exact,not_le]
    rfl
  have hn : packedCount (weightedRow l) = l.length := by
    rw [weightedRow,packedCount_pack,List.length_map]
  have he : rowIndex (weightedRow l) (natBits j) = i := by
    change (List.range (packedCount (weightedRow l))).findIdx p = i
    rw [hn]
    apply (List.findIdx_eq (by simpa using hi)).mpr
    constructor
    · rw [List.getElem_range]
      exact (hc i hi).mpr hu
    · intro r hr
      rw [List.getElem_range]
      exact Bool.eq_false_iff.mpr fun h => (not_lt_of_ge (hl r hr)) ((hc r (hr.trans hi)).mp h)
  rw [selectRowWord,he,weightedRow,fieldAt_pack _ _ (by simpa using hi),List.getElem_map,
    fieldAt_pack _ _ (by simp)]
  rfl

end SantaClaus
