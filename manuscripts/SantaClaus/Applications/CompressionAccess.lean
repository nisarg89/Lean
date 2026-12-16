import SantaClaus.Applications.CompressionInput
import SantaClaus.Applications.CompressionBounds

/-! Polynomial access to the original unbounded rows and to the
uniformly padded index bits used for every compressed query. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity ListReader

def masked (q : ℕ) (w : Word) (i j : ℕ) :=
  column (fixBit w i (Enumeration.decode (Equiv.refl (Fin q)) j))

def Raw.selected (r : Raw) (w : Word) (i j : ℕ) :=
  r.word i (masked r.q w i j)

-- uses: Enumeration.code_lt
theorem masked_lt (q : ℕ) (w : Word) (i j : ℕ) : masked q w i j < 2^q := by
  exact Enumeration.code_lt _ _

-- uses:
theorem recovered (k q : ℕ) (w : Word) (i : Fin k) :
    masked q w i.val 0 = column (recover k q w i) := by
  have he : Enumeration.decode (Equiv.refl (Fin q)) 0 = (0 : Bits q) := by
    funext l
    unfold Enumeration.decode
    rw [Equiv.refl_apply,Complexity.toBitsLE_eq_map_range,List.getElem?_eq_getElem (by simp),
      List.getElem_map,List.getElem_range]
    simp
    rfl
  rw [masked,he]
  rfl

-- uses: pad_width
theorem columns (r : Raw) : 2^r.q ≤ 4*(r.V+1) := by
  by_cases h : 1 ≤ r.V
  · exact (pad_width h).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  · simp [Raw.q,show r.V = 0 by omega]

variable {x w : Word → Word} {i j : Word → ℕ}

-- uses: cappedNat_fp fieldAt_fp
theorem tag_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).tag) := by
  exact cappedNat_fp (fieldAt_fp h (UnaryFn.const 0)) (UnaryFn.const 5)

-- uses: fieldAt_fp packedCount_fp
theorem k_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).k) := by
  exact packedCount_fp.comp (fieldAt_fp h (UnaryFn.const 1))

-- uses: fieldAt_fp
theorem d_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).d) := by
  exact ((UnaryFn.length (fieldAt_fp h (UnaryFn.const 1))).add
    (UnaryFn.length (fieldAt_fp h (UnaryFn.const 2)))).add (UnaryFn.const 1)

-- uses: tag_fp fieldAt_fp ListReader.width_fp
theorem V_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).V) := by
  have hp := fieldAt_fp h (UnaryFn.const 1)
  exact UnaryFn.ite (FPPred.eq (tag_fp h) (UnaryFn.const 4)) (UnaryFn.const 1)
    (width_fp hp ((UnaryFn.length hp).add (UnaryFn.const 1)))

-- uses: tag_fp fieldAt_fp ListReader.ready_fp
theorem enabled_fp (h : x ∈ FP) : FPPred (fun z => (read (x z)).enabled) := by
  exact (FPPred.eq (tag_fp h) (UnaryFn.const 4)).or (ready_fp (fieldAt_fp h (UnaryFn.const 1)))

-- uses: tag_fp fieldAt_fp ListReader.entry_fp ListReader.item_fp
theorem word_fp (h : x ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun z => (read (x z)).word (i z) (j z)) ∈ FP := by
  have hp := fieldAt_fp h (UnaryFn.const 1)
  exact (FPPred.eq (tag_fp h) (UnaryFn.const 4)).ite_mem_FP
    (item_fp hp hi hj) (entry_fp hp hi hj)

-- uses: V_fp
theorem q_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).q) := by
  apply ((UnaryFn.length (bits_mem_FP (V_fp h))).add (UnaryFn.const 1)).of_eq
  intro z
  simp only [Raw.q,Nat.size_eq_bits_len]

-- uses: k_fp q_fp
theorem budget_fp (h : x ∈ FP) : UnaryFn (fun z => (read (x z)).budget) := by
  exact (k_fp h).mul (q_fp h)

-- uses: q_fp V_fp columns
theorem columns_fp (h : x ∈ FP) : UnaryFn (fun z => 2^(read (x z)).q) := by
  have hc := (UnaryFn.const 4).mul ((V_fp h).add (UnaryFn.const 1))
  apply ((UnaryFn.const 2).powMin (q_fp h) hc).of_eq
  exact fun z => min_eq_left (columns _)

-- uses: q_fp columns_fp masked_lt
theorem masked_fp (h : x ∈ FP) (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun z => masked (read (x z)).q (w z) (i z) (j z)) := by
  let Q := fun z => (read (x z)).q
  let atBit := fun z t => (w z)[Q z*i z+t]?.getD ((Nat.toBitsLE (Q z) (j z))[t]?.getD false)
  have hq : UnaryFn Q := q_fp h
  have addr := (hq.mul hi).lift.add UnaryFn.index
  have fst := mem_FP_comp Cobham.fstBlock_mem_FP hw
  have sec := mem_FP_comp Cobham.fstBlock_mem_FP (toBitsLE_mem_FP hq hj)
  have bit := (FPPred.lt addr (UnaryFn.length fst)).ite_mem_FP
    (getBit_mem_FP fst addr) (getBit_mem_FP sec UnaryFn.index)
  have wr : (fun z => (List.range (Q z)).map (atBit z)) ∈ FP := by
    apply bitwise_mem_FP hq.mem_FP bit
    intro z t
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,atBit]
    split
    · rename_i ht
      simp only [List.getElem?_eq_getElem ht,Option.getD_some]
    · rename_i ht
      simp only [List.getElem?_eq_none (Nat.le_of_not_lt ht),Option.getD_none]
  let seq := fun z => List.ofFn ((fixBit (w z) (i z)
    (Enumeration.decode (Equiv.refl (Fin (Q z))) (j z))) ∘ (Equiv.refl _).symm)
  have hw' : seq ∈ FP := by
    apply mem_FP_of_eq wr
    intro z
    apply List.ext_getElem (by simp [seq])
    intro t ht ht'
    rw [List.getElem_map,List.getElem_range]
    simp only [seq,List.getElem_ofFn,Function.comp_apply,Equiv.refl_symm,
      Equiv.refl_apply,fixBit,Enumeration.decode,atBit]
  exact UnaryFn.fromBitsLE_of_le hw' (columns_fp h) (fun z => (masked_lt _ _ _ _).le)

-- uses: masked_fp word_fp
theorem selected_fp (h : x ∈ FP) (hw : w ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun z => (read (x z)).selected (w z) (i z) (j z)) ∈ FP := by
  exact word_fp h hi (masked_fp h hw hi hj)

end SantaClaus.Compression

