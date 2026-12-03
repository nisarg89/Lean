import EF1FPO.StronglyPolynomial.SignProductRAM
import EF1FPO.StronglyPolynomial.SignSearch

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5SignProductRAM EF1FPO.V5RamSize
open scoped BigOperators
namespace EF1FPO.V5SignProductRAM.SignSearchCheck

def Counts {D : ℕ} (pos neg : List (Fin D)) (v : Fin D → ℤ) : Prop :=
  ∀ i, v i = (pos.count i : ℤ) - (neg.count i : ℤ)

private theorem all_counts {D : ℕ} (r : Fin D → ℚ) (l : List (Fin D)) :
    (l.map r).prod = ∏ i, r i ^ l.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (by simpa using hi), pow_zero]

private theorem mul_compare (x y c : ℚ) (hc : 0 < c) : compare (x*c) (y*c) = compare x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right h hc)]
  · subst y
    simp
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right h hc)]

private theorem int_compare (x : ℤ) : compare (0:ℚ) (x:ℚ) = compare (0:ℤ) x := by
  rcases lt_trichotomy (0:ℤ) x with h | h | h
  · have hr : (0:ℚ) < (x:ℚ) := by exact_mod_cast h
    rw [compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr hr]
  · subst x
    simp
  · have hr : (x:ℚ) < (0:ℚ) := by exact_mod_cast h
    rw [compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr hr]
theorem sparse_sign {D : ℕ} (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (pos neg : List (Fin D)) (v : Fin D → ℤ) (hc : Counts pos neg v) :
    signOf (neg.map r).prod (pos.map r).prod (EF1FPO.V5SignSearch.highest v : ℚ) =
      EF1FPO.V5SignSearch.sign r v := by
  let common (i : Fin D) := min (pos.count i) (neg.count i)
  let c : ℚ := ∏ i, r i ^ common i
  have cpos : 0 < c := Finset.prod_pos (fun i _ => pow_pos (hr i) _)
  have hp (i : Fin D) : pos.count i = (v i).toNat + common i := by
    have he := hc i
    dsimp only [common]
    omega
  have hn (i : Fin D) : neg.count i = (-v i).toNat + common i := by
    have he := hc i
    dsimp only [common]
    omega
  have hp' : (pos.map r).prod = (∏ i, r i ^ (v i).toNat) * c := by
    rw [all_counts, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [hp i,pow_add])
  have hn' : (neg.map r).prod = (∏ i, r i ^ (-v i).toNat) * c := by
    rw [all_counts, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [hn i,pow_add])
  simp only [signOf, EF1FPO.V5SignSearch.sign, EF1FPO.V5SignSearch.products, hp', hn',
    mul_compare _ _ c cpos, int_compare]
  cases (compare (∏ i, r i ^ (-v i).toNat) (∏ i, r i ^ (v i).toNat)) <;> rfl

theorem sign_correct {D : ℕ} (s a H M W : ℕ) (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (pos neg : List (Fin D)) (v : Fin D → ℤ) (hc : Counts pos neg v) (m : Mem)
    (hm : Safe W m) (hp : Sparse s a a (a+1) (pos.map r) m) (hn : Sparse s a (a+2) (a+3) (neg.map r) m)
    (hhighest : m.data (s+3) = (EF1FPO.V5SignSearch.highest v : ℚ))
    (hheight : ∀ i, Height H (r i)) (hM : pos.length+neg.length ≤ M) (hw : 3+2*(H*M) ≤ W) :
    ∃ t, (fragment s a).Run (fun x : ℚ => ratBits x ≤ W) m (7*M+16) t ∧
      t.data (s+5) = code (EF1FPO.V5SignSearch.sign r v) ∧
      (∀ i, i < s ∨ i = s+3 ∨ s+5 < i → t.data i = m.data i) ∧
      (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) := by
  have hh : ∀ q ∈ pos.map r ++ neg.map r, Height H q := by
    intro q h
    rcases List.mem_append.mp h with hp | hn
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact hheight i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      exact hheight i
  obtain ⟨t,ht,hs,hf,hi⟩ := fragment_correct s a H M W (pos.map r) (neg.map r) m
    hm hp hn hh (by simpa) hw
  exact ⟨t,ht,by simpa only [hhighest,sparse_sign r hr pos neg v hc] using hs,hf,hi⟩


theorem sign_correct_of_bits {D : ℕ} (s a L M W : ℕ) (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (pos neg : List (Fin D)) (v : Fin D → ℤ) (hc : Counts pos neg v) (m : Mem)
    (hm : Safe W m) (hp : Sparse s a a (a+1) (pos.map r) m) (hn : Sparse s a (a+2) (a+3) (neg.map r) m)
    (hhighest : m.data (s+3) = (EF1FPO.V5SignSearch.highest v : ℚ))
    (hbits : ∀ i, ratBits (r i) ≤ L) (hM : pos.length+neg.length ≤ M) (hw : 3+2*(L*M) ≤ W) :
    ∃ t, (fragment s a).Run (fun x : ℚ => ratBits x ≤ W) m (7*M+16) t ∧
      t.data (s+5) = code (EF1FPO.V5SignSearch.sign r v) ∧
      (∀ i, i < s ∨ i = s+3 ∨ s+5 < i → t.data i = m.data i) ∧
      (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) := by
  exact sign_correct s a L M W r hr pos neg v hc m hm hp hn hhighest
    (fun i => height_of_ratBits (hbits i)) hM hw


end EF1FPO.V5SignProductRAM.SignSearchCheck
