import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostQueryRAM
import OAI.Optimization.LinearProgramming.RAM.Array

/-! The physical read, compare and append step in the dense signed threshold table. -/
set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseCellRAM

open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQuery BivaluedCostQueryRAM

def loadValues : Block := Block.straight [.load 0 0, .load 1 1, .load 2 2, .load 3 3]

def writeFlag : Block := .branch (.scalarLT 9 10) (.op (.const 11 1)) (.op (.const 11 0))

def cell : Block := .seq loadValues <| .seq query <| .seq writeFlag <|
  .seq (.op (.store 4 11)) (.op (.incr 4 4))

def entry (s : Memory ℚ) (j : ℕ) := s.data (s.index j)

def flag (s : Memory ℚ) : ℚ := if
    left (entry s 0) (entry s 1) (entry s 2) (entry s 3) (s.data 4) <
      right (entry s 0) (entry s 1) (entry s 2)
  then 1 else 0

private theorem load_step {B : ℕ} (m : Memory ℚ) (hm : safe B m) (j : ℕ) {v : ℚ}
    (eqn : m.data (m.index j) = v) :
    Block.Eval (safe B) (.op (.load j j)) m 1 (m.putData j v) := by
  subst v
  exact Block.Eval.op_load m j j hm
    (Memory.AllData.putData (P := fun x => ratBits x ≤ B) hm j (hm _))

private theorem flag_step {H : ℕ} (m : Memory ℚ) (hm : safe (3+16*(H+1)) m) :
    ∃ t ≤ 3, Block.Eval (safe (3+16*(H+1))) writeFlag m t
      (m.putData 11 (if m.data 9 < m.data 10 then 1 else 0)) := by
  unfold writeFlag
  by_cases e : m.data 9 < m.data 10
  · simp only [if_pos e]
    refine ⟨3, le_rfl, .branchTrue (k := 1) (show (Cond.scalarLT 9 10).test m = true from by simp [Cond.test,e]) ?_⟩
    exact .op hm (Memory.AllData.putData (P := fun x => ratBits x ≤ _) hm 11
      (show ratBits (1:ℚ) ≤ 3+16*(H+1) from (by decide : ratBits (1:ℚ) ≤ 4).trans (by omega)))
      (fun _ => rfl)
  · simp only [if_neg e]
    refine ⟨2, by decide, .branchFalse (k := 1) (show (Cond.scalarLT 9 10).test m = false from by simp [Cond.test,e]) ?_⟩
    exact .op hm (Memory.AllData.putData (P := fun x => ratBits x ≤ _) hm 11
      (show ratBits (0:ℚ) ≤ 3+16*(H+1) from (by decide : ratBits (0:ℚ) ≤ 4).trans (by omega)))
      (fun _ => rfl)

theorem execution {H : ℕ} (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (hraw : ∀ j < 4, 12 ≤ s.index j ∧ Height H (entry s j))
    (htarget : 12 ≤ s.index 4) (hshift : Height H (s.data 4)) :
    ∃ t steps, steps ≤ 19 ∧ Block.Eval (safe (3+16*(H+1))) cell s steps t ∧
      t.data (s.index 4) = flag s ∧ t.index 4 = s.index 4 + 1 ∧ t.data 4 = s.data 4 ∧
      (∀ j, j ≠ 4 → t.index j = s.index j) ∧
      ∀ j, 12 ≤ j → j ≠ s.index 4 → t.data j = s.data j := by
  let p₁ := s.putData 0 (entry s 0)
  let p₂ := p₁.putData 1 (entry s 1)
  let p₃ := p₂.putData 2 (entry s 2)
  let p := p₃.putData 3 (entry s 3)
  have nonalias (j a : ℕ) (hj : j < 4) (ha : a < 4) : s.index j ≠ a := by
    have := (hraw j hj).1
    omega
  have e₁ : Block.Eval _ (.op (.load 0 0)) s 1 p₁ := load_step s hs 0 rfl
  have e₂ : Block.Eval _ (.op (.load 1 1)) p₁ 1 p₂ := load_step _ e₁.safe_end 1 (by
    simp [p₁, entry, nonalias 1 0 (by decide) (by decide)])
  have e₃ : Block.Eval _ (.op (.load 2 2)) p₂ 1 p₃ := load_step _ e₂.safe_end 2 (by
    simp [p₂,p₁,entry,nonalias 2 1 (by decide) (by decide),nonalias 2 0 (by decide) (by decide)])
  have e₄ : Block.Eval _ (.op (.load 3 3)) p₃ 1 p := load_step _ e₃.safe_end 3 (by
    simp [p₃,p₂,p₁,entry,nonalias 3 2 (by decide) (by decide),
      nonalias 3 1 (by decide) (by decide),nonalias 3 0 (by decide) (by decide)])
  have load : Block.Eval _ loadValues s 4 p := e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip e₄.safe_end))))
  have vals (j : ℕ) (hj : j < 4) : p.data j = entry s j := by
    interval_cases j <;> simp [p,p₃,p₂,p₁]
  have shift : p.data 4 = s.data 4 := by simp [p,p₃,p₂,p₁]
  have raw (j : ℕ) (hj : j < 5) : Height H (p.data j) := by
    by_cases h : j < 4
    · rw [vals j h]; exact (hraw j h).2
    · have eq : j = 4 := by omega
      simpa only [eq,shift] using hshift
  obtain ⟨k,hk,queryRun⟩ := BivaluedCostQueryRAM.execution p load.safe_end raw
  let z := finalMemory p
  obtain ⟨leftEq,rightEq,idx,frame⟩ := BivaluedCostQueryRAM.results p
  have zidx : z.index = s.index := idx
  have flagEq : (if z.data 9 < z.data 10 then (1:ℚ) else 0) = flag s := by
    simp only [z,leftEq,rightEq,vals 0 (by decide),vals 1 (by decide),vals 2 (by decide),
      vals 3 (by decide),shift,flag]
  obtain ⟨l,hl,flagRun⟩ := flag_step z queryRun.safe_end
  rw [flagEq] at flagRun
  let b := z.putData 11 (flag s)
  let dest := s.index 4
  let w := b.putData dest (flag s)
  have fs : safe _ b := flagRun.safe_end
  have fs' : safe (3+16*(H+1)) w := Memory.AllData.putData (P := fun q => ratBits q ≤ _) fs dest
    (by simpa [b] using fs 11)
  have destEq : b.index 4 = dest := congrFun zidx 4
  have bitEq : b.data 11 = flag s := by simp [b]
  have st : Block.Eval (safe (3+16*(H+1))) (.op (.store 4 11)) b 1 w := by
    simpa only [destEq,bitEq] using Block.Eval.op_store b 4 11 fs (by simpa only [destEq,bitEq] using fs')
  have inc : Block.Eval (safe (3+16*(H+1))) (.op (.incr 4 4)) w 1 (w.putIndex 4 (dest+1)) := by
    have ptr : w.index 4 = dest := destEq
    simpa only [ptr] using Block.Eval.op_incr w 4 4 fs' fs'
  refine ⟨_,_,by omega,load.seq (queryRun.seq (flagRun.seq (st.seq inc))),?_,?_,?_,?_,?_⟩
  · simp [w,dest]
  · simp [dest]
  · have hd : (4:ℕ) ≠ dest := by dsimp [dest]; omega
    simpa [w,b,hd] using (frame 4 (Or.inl (by decide))).trans shift
  · intro j h
    simp [w,b,h,zidx]
  · intro j hj hne
    have outside : 10 < j := by omega
    have h11 : j ≠ 11 := by omega
    have hp : p.data j = s.data j := by
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      simp [p,p₃,p₂,p₁,h0,h1,h2,h3]
    simpa [w,b,dest,hne,h11] using (frame j (Or.inr outside)).trans hp

end FairDivision.FE.MixedManna.Interval.BivaluedDenseCellRAM
