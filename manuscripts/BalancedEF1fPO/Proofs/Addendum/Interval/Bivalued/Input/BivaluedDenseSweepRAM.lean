import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseCellRAM

/-! A single sweep emits every integer shift for a fixed four-tuple of physical raw entries. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseSweepRAM
open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQuery BivaluedCostQueryRAM
open BivaluedDenseCellRAM

def sweep : Block := .seq (.op (.copy 4 13))
  (.forRange 5 6 (.seq cell (.op (.add 4 4 12))))

def flagAt (s : Memory ℚ) (r j : ℕ) : ℚ :=
  if left (entry s 0) (entry s 1) (entry s 2) (entry s 3) ((j:ℚ)-r) <
      right (entry s 0) (entry s 1) (entry s 2) then 1 else 0

private structure At (H r : ℕ) (s : Memory ℚ) (j : ℕ) (t : Memory ℚ) : Prop where
  bound : safe (3+16*(H+1)) t
  counter : t.index 5 = j
  cursor : t.index 4 = s.index 4+j
  value : t.data 4 = (j:ℚ)-r
  flags : ∀ i < j, t.data (s.index 4+i) = flagAt s r i
  indices : ∀ i, i ≠ 4 → i ≠ 5 → t.index i = s.index i
  data : ∀ i, 12 ≤ i → (i < s.index 4 ∨ s.index 4+j ≤ i) → t.data i = s.data i

theorem execution {H r : ℕ} (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (one : s.data 12 = 1) (low : s.data 13 = -(r:ℚ)) (size : s.index 6 = 2*r+1)
    (inputs : ∀ j < 4, 16 ≤ s.index j ∧ s.index j < s.index 4 ∧ Height H (entry s j))
    (target : 16 ≤ s.index 4) (shifts : ∀ j ≤ 2*r+1, Height H ((j:ℚ)-r)) :
    ∃ t k, k ≤ (2*r+1)*23+3 ∧ Block.Eval (safe (3+16*(H+1))) sweep s k t ∧
      t.index 4 = s.index 4+(2*r+1) ∧
      (∀ j < 2*r+1, t.data (s.index 4+j) = flagAt s r j) ∧
      (∀ j, j ≠ 4 → j ≠ 5 → t.index j = s.index j) ∧
      ∀ j, 12 ≤ j → (j < s.index 4 ∨ s.index 4+(2*r+1) ≤ j) → t.data j = s.data j := by
  let z := s.putData 4 (s.data 13)
  have start : Block.Eval (safe (3+16*(H+1))) (.op (.copy 4 13)) s 1 z :=
    Block.Eval.op_copy s 4 13 hs (Memory.AllData.putData (P := fun q => ratBits q ≤ _) hs 4 (hs 13))
  have init : At H r s 0 (z.putIndex 5 0) := by
    refine ⟨start.safe_end,by simp,by simp [z],by simp [z,low],by simp,?_,?_⟩
    · intro j h4 h5
      simp [z,h5]
    · intro j hj _
      have h4 : j ≠ 4 := by omega
      simp [z,h4]
  have info (j : ℕ) (t : Memory ℚ) (h : At H r s j t) :
      safe (3+16*(H+1)) t ∧ t.index 5 = j ∧ t.index 6 = 2*r+1 :=
    ⟨h.bound,h.counter,(h.indices 6 (by decide) (by decide)).trans size⟩
  have step (j : ℕ) (hj : j < 2*r+1) (t : Memory ℚ) (h : At H r s j t) :
      ∃ w k, k ≤ 20 ∧ Block.Eval (safe (3+16*(H+1))) (.seq cell (.op (.add 4 4 12))) t k w ∧
        At H r s (j+1) (w.putIndex 5 (w.index 5+1)) := by
    have rawEq (i : ℕ) (hi : i < 4) : entry t i = entry s i := by
      have hz := inputs i hi
      simp only [entry,h.indices i (by omega) (by omega)]
      exact h.data _ (by omega) (Or.inl hz.2.1)
    have rawHeight (i : ℕ) (hi : i < 4) : 12 ≤ t.index i ∧ Height H (entry t i) := by
      rw [h.indices i (by omega) (by omega),rawEq i hi]
      exact ⟨(by have := (inputs i hi).1; omega),(inputs i hi).2.2⟩
    obtain ⟨u,k,hk,run,written,ptr,scalar,idx,frame⟩ :=
      BivaluedDenseCellRAM.execution t h.bound rawHeight (by rw [h.cursor];omega)
        (by rw [h.value];exact shifts j hj.le)
    have f : flag t = flagAt s r j := by
      simp only [flag,flagAt,rawEq 0 (by decide),rawEq 1 (by decide),
        rawEq 2 (by decide),rawEq 3 (by decide),h.value]
    have uone : u.data 12 = 1 := by
      rw [frame 12 (by decide) (by rw [h.cursor];omega),h.data 12 (by decide) (Or.inl (by omega)),one]
    let x := ((j+1:ℕ):ℚ)-r
    have next : u.data 4 + u.data 12 = x := by rw [scalar,h.value,uone]; dsimp [x]; push_cast;ring
    let w := u.putData 4 x
    have hbits : ratBits x ≤ 3+16*(H+1) := (shifts (j+1) (by omega)).ratBits.trans (by omega)
    have good : safe (3+16*(H+1)) w :=
      Memory.AllData.putData (P := fun q => ratBits q ≤ _) run.safe_end 4 hbits
    have inc : Block.Eval (safe (3+16*(H+1))) (.op (.add 4 4 12)) u 1 w := by
      simpa only [next] using Block.Eval.op_add u 4 4 12 run.safe_end (by simpa only [next] using good)
    refine ⟨w,k+1,by omega,run.seq inc,good,?_,?_,?_,?_,?_,?_⟩
    · simp [w,idx 5 (by decide),h.counter]
    · simp [w,ptr,h.cursor,Nat.add_assoc]
    · simp [w,x]
    · intro i hi
      have high : 12 ≤ s.index 4+i := by omega
      have outside : s.index 4+i ≠ 4 := by omega
      simp only [Memory.putIndex_data,w,Memory.putData_ne _ outside]
      by_cases eq : i = j
      · subst i
        rw [← h.cursor,written,f]
      · rw [frame _ high (by rw [h.cursor];omega),h.flags i (by omega)]
    · intro i h4 h5
      simp [w,h5,idx i h4,h.indices i h4 h5]
    · intro i hi far
      have h4 : i ≠ 4 := by omega
      have ht : i ≠ t.index 4 := by rw [h.cursor];omega
      simp only [Memory.putIndex_data,w,Memory.putData_ne _ h4,frame i hi ht]
      exact h.data i hi (by omega)
  obtain ⟨t,k,hk,run,final⟩ := Block.Eval.forRange_invariant 5 6 (2*r+1) 20 (At H r s) z
    start.safe_end init info step
  exact ⟨t,1+k,by omega,start.seq run,final.cursor,final.flags,final.indices,final.data⟩
end FairDivision.FE.MixedManna.Interval.BivaluedDenseSweepRAM
