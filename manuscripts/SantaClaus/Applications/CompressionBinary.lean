import SantaClaus.Applications.CompressionSeeds
import SantaClaus.Applications.CompressionAccess
import SantaClaus.Hardness.XorRows

/-! The binary map and exact XOR check operate on zero-extended raw words. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity Finset

def digit (v : Word) (j : ℕ) := (v[j]?.getD false).toNat

def bitsum (r : Raw) (w : Word) (j : ℕ) :=
  (∑ i ∈ range r.k, digit (r.selected w i 0) j) + digit r.target j

def weight (v seed : Word) (d i : ℕ) :=
  ∑ j ∈ range d, digit v j * digit seed (j+d*i)

def compressed (v seed : Word) (d m : ℕ) :=
  (List.range m).map fun i => decide (weight v seed d i % 2 = 1)

-- uses:
theorem word_digit (v : Word) (j : ℕ) :
    (Nat.fromBitsLE v).testBit j = v[j]?.getD false := by
  by_cases h : j < v.length
  · have he := congrArg (fun l : Word => l[j]?.getD false) (Nat.toBitsLE_fromBitsLE v)
    rw [Complexity.toBitsLE_eq_map_range,List.getElem?_eq_getElem (by simp [h]),
      List.getElem_map,List.getElem_range,Option.getD_some] at he
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact he
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow ((Nat.fromBitsLE_lt_pow_length v).trans_le hh),
    List.getElem?_eq_none (Nat.le_of_not_lt h),Option.getD_none]

-- uses:
theorem bool_sum {ι : Type} (f : ι → Bool) (s : Finset ι) :
    (∑ i ∈ s, f i).toNat ≡ ∑ i ∈ s, (f i).toNat [MOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact Nat.ModEq.refl _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Bool.add_eq_xor]
    apply Nat.ModEq.trans _ ((Nat.ModEq.refl (f i).toNat).add ih)
    cases (f i) <;> cases (∑ j ∈ s, f j) <;> decide

-- uses: XorRows.parity word_digit xor_small binary_inj recovered word_width
theorem bitsum_iff (r : Raw) (w : Word) :
    (∀ j < r.d, bitsum r w j % 2 = 0) ↔
      parity r.naturals (recover r.k r.q w) = Nat.fromBitsLE r.target := by
  let xs := List.ofFn fun i : Fin r.k => Nat.fromBitsLE (r.selected w i.val 0)
  have eq : parity r.naturals (recover r.k r.q w) = xs.foldl Nat.xor 0 := by
    simp only [xs,parity,Raw.selected,recovered r.k,Raw.naturals]
  have small : xs.foldl Nat.xor 0 < 2^r.d := by
    apply xor_small _ (by positivity)
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.fromBitsLE_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide) (word_width r _ _))
  have target : Nat.fromBitsLE r.target < 2^r.d :=
    (Nat.fromBitsLE_lt_pow_length _).trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold Raw.d; omega))
  rw [eq,← binary_inj small target,funext_iff]
  have he (j : ℕ) : bitsum r w j % 2 = 0 ↔
      (xs.foldl Nat.xor 0).testBit j = (Nat.fromBitsLE r.target).testBit j := by
    rw [← XorRows.parity,Nat.even_iff,bitsum,← Fin.sum_univ_eq_sum_range]
    simp only [xs,List.map_ofFn,List.sum_ofFn,Function.comp_apply,XorRows.digit,
      word_digit,digit]
  exact ⟨fun h j => (he _).mp (h j.val j.isLt),fun h j hj => (he j).mpr (h ⟨j,hj⟩)⟩

-- uses: bool_sum word_digit
theorem compressed_eq (v seed : Word) (d m : ℕ) :
    Nat.fromBitsLE (compressed v seed d m) = shrink (matrix d m seed) (Nat.fromBitsLE v) := by
  let f := LinearCompression.hash (matrix d m seed) (binary d (Nat.fromBitsLE v))
  have he (i : Fin m) : (f i).toNat ≡ weight v seed d i.val [MOD 2] := by
    rw [weight,← Fin.sum_univ_eq_sum_range]
    unfold f LinearCompression.hash dotProduct
    apply Nat.ModEq.trans (bool_sum _ _)
    unfold Nat.ModEq
    apply congrArg (· % 2)
    apply Finset.sum_congr rfl
    intro j _
    simp only [matrix,binary,word_digit,Bool.mul_eq_and,digit]
    cases v[j.val]?.getD false <;> cases seed[j.val+d*i.val]?.getD false <;> rfl
  refine congrArg Nat.fromBitsLE (show compressed v seed d m =
    List.ofFn (f ∘ (Equiv.refl _).symm) from ?_)
  apply List.ext_getElem (by simp [compressed])
  intro i hi hi'
  have hl : i < m := by simpa [compressed] using hi
  simp only [compressed,List.getElem_map,List.getElem_range,List.getElem_ofFn,
    Function.comp_apply,Equiv.refl_symm,Equiv.refl_apply]
  have h := he ⟨i,hl⟩
  change (f ⟨i,hl⟩).toNat % 2 = weight v seed d i % 2 at h
  rw [← h]
  cases f ⟨i,hl⟩ <;> decide

variable {x v w seed : Word → Word} {j d m : Word → ℕ}

-- uses:
theorem digit_fp (hv : v ∈ FP) (hj : UnaryFn j) :
    UnaryFn (fun z => digit (v z) (j z)) := by
  apply (UnaryFn.ite (FPPred.getBit hv hj) (UnaryFn.const 1) (UnaryFn.const 0)).of_eq
  intro z
  unfold digit
  cases (v z)[j z]?.getD false <;> rfl

-- uses: digit_fp selected_fp k_fp
theorem bitsum_fp (hx : x ∈ FP) (hw : w ∈ FP) (hj : UnaryFn j) :
    UnaryFn (fun z => bitsum (read (x z)) (w z) (j z)) := by
  have h := digit_fp (selected_fp (mem_FP_comp pairFst_mem_FP hx)
    (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index (UnaryFn.const 0)) hj.lift
  apply (((k_fp hx).sum h).add (digit_fp (fieldAt_fp hx (UnaryFn.const 2)) hj)).of_eq
  intro z
  simp only [bitsum,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  rfl

-- uses: bitsum_iff bitsum_fp d_fp
theorem parity_fp (hx : x ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => parity (read (x z)).naturals
      (recover (read (x z)).k (read (x z)).q (w z)) = Nat.fromBitsLE (read (x z)).target) := by
  have h := bitsum_fp (mem_FP_comp pairFst_mem_FP hx)
    (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index
  have he := FPPred.eq (h.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  refine (FPPred.forall_lt (d_fp hx) he).of_iff fun z => ?_
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,bitsum_iff]

-- uses: digit_fp
theorem weight_fp (hv : v ∈ FP) (hs : seed ∈ FP) (hd : UnaryFn d) (hj : UnaryFn j) :
    UnaryFn (fun z => weight (v z) (seed z) (d z) (j z)) := by
  have h := (digit_fp (mem_FP_comp pairFst_mem_FP hv) UnaryFn.index).mul
    (digit_fp (mem_FP_comp pairFst_mem_FP hs) (UnaryFn.index.add (hd.mul hj).lift))
  apply (hd.sum h).of_eq
  intro z
  simp only [weight,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: weight_fp
theorem compressed_fp (hv : v ∈ FP) (hs : seed ∈ FP) (hd : UnaryFn d) (hm : UnaryFn m) :
    (fun z => compressed (v z) (seed z) (d z) (m z)) ∈ FP := by
  have h := weight_fp (mem_FP_comp pairFst_mem_FP hv)
    (mem_FP_comp pairFst_mem_FP hs) hd.lift UnaryFn.index
  have he := FPPred.eq (h.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  apply bitwise_mem_FP hm.mem_FP he.flag_mem_FP
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

end SantaClaus.Compression
