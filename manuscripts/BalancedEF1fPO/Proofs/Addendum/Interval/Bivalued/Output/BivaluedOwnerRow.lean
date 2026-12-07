import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostQueryRAM
import OAI.Optimization.LinearProgramming.RAM.Loops
import OAI.Optimization.LinearProgramming.RAM.Array

/-! A bounded scalar RAM scan decodes the unary owner in one marked output row. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedOwnerRow
open OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM

def advance : Block := .straight (List.replicate 4 (.incr 6 6))
def step : Block := .seq (.op (.load 1 6)) (.seq (.op (.add 0 0 1)) advance)
def row : Block := .seq (.op (.const 0 0)) (.forRange 3 52 step)

private theorem moves {B : ℕ} (k : ℕ) (s : Memory ℚ) (hs : safe B s) :
    ∃ t, Block.Eval (safe B) (.straight (List.replicate k (.incr 6 6))) s k t ∧
      t.index 6=s.index 6+k ∧ t.data=s.data ∧ ∀ i, i ≠ 6 → t.index i=s.index i := by
  induction k generalizing s with
  | zero => exact ⟨s,.skip hs,by simp,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    let u := s.putIndex 6 (s.index 6+1)
    have first : Block.Eval (safe B) (.op (.incr 6 6)) s 1 u := .op_incr s _ _ hs hs
    obtain ⟨t,rest,cells,hd,hi⟩ := ih u hs
    refine ⟨t,?_,?_,hd,?_⟩
    · simpa only [List.replicate_succ,Block.straight,Nat.add_comm 1] using first.seq rest
    · rw [cells];simp [u];omega
    · intro i h;simpa [u,h] using hi i h

theorem execution {B n a : ℕ} (s : Memory ℚ) (hs : safe B s) (hn : s.index 52=n) (ha : a ≤ n)
    (room : 2 ≤ s.index 6) (small : ∀ k ≤ n, ratBits (k:ℚ) ≤ B)
    (cells : ∀ i < n, s.data (s.index 6 + 4*i) = if i < a then 1 else 0) :
    ∃ t, Block.Eval (safe B) row s (9*n+3) t ∧
      t.data 0=(a:ℚ) ∧ t.index 6=s.index 6+4*n ∧
      (∀ i, 2 ≤ i → t.data i=s.data i) ∧
      ∀ i, i ≠ 3 → i ≠ 6 → t.index i=s.index i := by
  let z := s.putData 0 0
  have sz : safe B z := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) hs 0 (by simpa using small 0 (Nat.zero_le n))
  have start : Block.Eval (safe B) (.op (.const 0 0)) s 1 z := .op_const s _ _ hs sz
  let I (j : ℕ) (t : Memory ℚ) := safe B t ∧ t.index 3=j ∧ t.index 6=s.index 6+4*j ∧
    t.data 0=((min j a:ℕ):ℚ) ∧ (∀ i, 2 ≤ i → t.data i=s.data i) ∧
    ∀ i, i ≠ 3 → i ≠ 6 → t.index i=s.index i
  have init : I 0 (z.putIndex 3 0) := by
    refine ⟨sz,by simp,by simp [z],by simp [z],?_,?_⟩
    · intro i hi;simp [z,show i ≠ 0 by omega]
    · intro i hi hj;simp [z,hi]
  have inv (j : ℕ) (t : Memory ℚ) (ht : I j t) : safe B t ∧ t.index 3=j ∧ t.index 52=n :=
    ⟨ht.1,ht.2.1,(ht.2.2.2.2.2 52 (by decide) (by decide)).trans hn⟩
  have next (j : ℕ) (hj : j<n) (t : Memory ℚ) (ht : I j t) :
      ∃ u, Block.Eval (safe B) step t 6 u ∧ I (j+1) (u.putIndex 3 (u.index 3+1)) := by
    obtain ⟨st,idx,ptr,acc,fd,fi⟩ := ht
    let u := t.putData 1 (t.data (t.index 6))
    have su : safe B u := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) st 1 (st _)
    have load : Block.Eval (safe B) (.op (.load 1 6)) t 1 u := .op_load t _ _ st su
    have read : u.data 1 = if j < a then 1 else 0 := by
      rw [show u.data 1=t.data (t.index 6) by simp [u], ptr, fd _ (by omega)]
      exact cells j hj
    have val : u.data 0 + u.data 1 = ((min (j+1) a:ℕ):ℚ) := by
      rw [read]
      have ua : u.data 0 = ((min j a:ℕ):ℚ) := by simpa [u] using acc
      rw [ua]
      by_cases under : j < a
      · simp [under,Nat.min_eq_left (Nat.le_of_lt under)]
      · simp [under,Nat.min_eq_right (by omega : a ≤ j),Nat.min_eq_right (by omega : a ≤ j+1)]
    let v := u.putData 0 (u.data 0 + u.data 1)
    have sv : safe B v := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) su 0 (by
      rw [val];exact small _ ((Nat.min_le_right _ _).trans ha))
    have plus : Block.Eval (safe B) (.op (.add 0 0 1)) u 1 v := .op_add u _ _ _ su sv
    obtain ⟨out,move,cursor,hd,hi⟩ := moves 4 v sv
    refine ⟨out,load.seq (plus.seq move),move.safe_end,?_,?_,?_,?_,?_⟩
    · simp [hi 3 (by decide),v,u,idx]
    · simp [cursor,v,u,ptr];omega
    · simpa [hd,v] using val
    · intro i h;simp [hd,v,u,show i ≠ 0 by omega,show i ≠ 1 by omega,fd i h]
    · intro i h h';simp [h,hi i h',v,u,fi i h h']
  obtain ⟨t,loop,ht⟩ := Block.Eval.forRange_invariant_exact (body:=step) 3 52 n 6 I z sz init inv next
  refine ⟨t,?_,?_,ht.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩
  · rw [show 9*n+3=1+(n*(6+3)+2) by omega];exact start.seq loop
  · simpa [Nat.min_eq_right ha] using ht.2.2.2.1

end FairDivision.FE.MixedManna.Interval.BivaluedOwnerRow
