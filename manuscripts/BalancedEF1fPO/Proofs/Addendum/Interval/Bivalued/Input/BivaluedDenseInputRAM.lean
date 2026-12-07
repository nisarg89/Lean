import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseTraversalRAM
import OAI.Optimization.LinearProgramming.RAM.RAMIndex
import OAI.Optimization.LinearProgramming.RAM.CallableBootScalarStage

/-! Public two-dimensional input placement for the dense signed comparison machine. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseInputRAM
open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM
open Tape

def number : AddressTerm 2 := .reg 0 * .reg 1
def radius : AddressTerm 2 := .reg 0 + .reg 1 + 2
def capacity : AddressTerm 2 := 2*number+16

def layout : List (ℕ × AddressTerm 2) :=
  [(2,number),(11,radius),(12,2*radius+1),(13,capacity+1+number),(14,capacity),
    (9,.reg 0),(10,.reg 1)]

def setTerms : List (ℕ × AddressTerm 2) → Block
  | [] => .skip
  | (dst,e)::rest => .seq (e.code 16) (.seq (.op (.addrCopy dst 16)) (setTerms rest))

def shiftBlock : Block :=
  .seq (.op (.const 12 1)) (.seq (.op (.const 13 0))
    (.forRange 15 11 (.op (.sub 13 13 12))))

def boot : Block := .seq (setTerms layout) (.seq (.op (.addrCopy 0 14))
  (.seq Callable.Boot.scalarStage (.seq (Block.straight [.addrCopy 8 13,.addrCopy 4 13,.addrCopy 6 12])
    shiftBlock)))

private def charges (env : Fin 2 → ℕ) : List (ℕ × AddressTerm 2) → ℕ
  | [] => 0
  | (_,e)::rest => e.cost env+1+charges env rest

private def registers (env : Fin 2 → ℕ) : List (ℕ × AddressTerm 2) → (ℕ → ℕ) → ℕ → ℕ
  | [], ix => ix
  | (i,e)::rest, ix => registers env rest (Function.update ix i (e.value env))

private theorem registers_at (env : Fin 2 → ℕ) (jobs : List (ℕ × AddressTerm 2))
    (i : ℕ) (f g : ℕ → ℕ) (eqn : f i = g i) :
    registers env jobs f i = registers env jobs g i := by
  induction jobs generalizing f g with
  | nil => exact eqn
  | cons job rest ih =>
    apply ih
    by_cases h : i=job.1 <;> simp [Function.update,h,eqn]

private theorem term_runs {B : ℕ} (env : Fin 2 → ℕ) (jobs : List (ℕ × AddressTerm 2))
    (small : ∀ x ∈ jobs, 2 ≤ x.1 ∧ x.1 < 16) (s : Memory ℚ) (hs : safe B s)
    (atEnv : ∀ i : Fin 2, s.index i.val = env i) :
    ∃ t k, k ≤ charges env jobs ∧ Block.Eval (safe B) (setTerms jobs) s k t ∧
      t.data = s.data ∧ ∀ i < 16, t.index i = registers env jobs s.index i := by
  induction jobs generalizing s with
  | nil => exact ⟨s,0,by rfl,.skip hs,rfl,fun _ _ => rfl⟩
  | cons job rest ih =>
    obtain ⟨dst,e⟩ := job
    have hd := small (dst,e) List.mem_cons_self
    obtain ⟨k,u,run,ck,data,frame,result⟩ :=
      e.correct (P := fun q => ratBits q ≤ B) env 16 s (by decide) atEnv hs
    let w := u.putIndex dst (u.index 16)
    have cp : Block.Eval (safe B) (.op (.addrCopy dst 16)) u 1 w :=
      Block.Eval.op_addrCopy u dst 16 run.safe_end run.safe_end
    have wval (i : ℕ) (hi : i < 16) :
        w.index i = Function.update s.index dst (e.value env) i := by
      by_cases h : i = dst
      · simp [w,h,result]
      · simp [w,h,Function.update_of_ne,frame i hi]
    have env' (i : Fin 2) : w.index i.val = env i := by
      have ne : i.val ≠ dst := by have := i.isLt; omega
      simpa [wval i.val (by have := i.isLt; omega), Function.update_of_ne ne] using atEnv i
    obtain ⟨t,l,cl,lRun,dt,it⟩ := ih (fun x hx => small x (List.mem_cons_of_mem _ hx)) w cp.safe_end env'
    refine ⟨t,k+(1+l),by dsimp [charges];omega,run.seq (cp.seq lRun),dt.trans data,?_⟩
    intro i hi
    rw [it i hi]
    exact registers_at env rest i _ _ (wval i hi)

private theorem shift_spec {H r : ℕ} (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (size : s.index 11 = r) (scale : ∀ j ≤ r, Height H (-(j:ℚ))) :
    ∃ t k, k ≤ 4*r+4 ∧ Block.Eval (safe (3+16*(H+1))) shiftBlock s k t ∧
      t.data 12 = 1 ∧ t.data 13 = -(r:ℚ) ∧
      (∀ i, i ≠ 15 → t.index i = s.index i) ∧ ∀ i, 16 ≤ i → t.data i = s.data i := by
  let x := s.putData 12 1
  let z := x.putData 13 0
  have c1 : Block.Eval (safe (3+16*(H+1))) (.op (.const 12 1)) s 1 x :=
    .op hs (Memory.AllData.putData (P := fun q => ratBits q ≤ _) hs 12
      (show ratBits (1:ℚ) ≤ _ from (by decide : ratBits (1:ℚ) ≤ 4).trans (by omega))) (fun _ => rfl)
  have c0 : Block.Eval (safe (3+16*(H+1))) (.op (.const 13 0)) x 1 z :=
    .op c1.safe_end (Memory.AllData.putData (P := fun q => ratBits q ≤ _) c1.safe_end 13
      (show ratBits (0:ℚ) ≤ _ from (by decide : ratBits (0:ℚ) ≤ 4).trans (by omega))) (fun _ => rfl)
  let I (j : ℕ) (t : Memory ℚ) := safe (3+16*(H+1)) t ∧ t.index 15=j ∧ t.data 12=1 ∧
      t.data 13=-(j:ℚ) ∧ (∀ i, i ≠ 15 → t.index i = s.index i) ∧
      ∀ i, 16 ≤ i → t.data i = s.data i
  have init : I 0 (z.putIndex 15 0) := by
    refine ⟨c0.safe_end,by simp,by simp [z,x],by simp [z],?_,?_⟩
    · intro i ne
      simp [z,x,ne]
    · intro i hi
      have h12 : i ≠ 12 := by omega
      have h13 : i ≠ 13 := by omega
      simp [z,x,h12,h13]
  have info (j : ℕ) (t : Memory ℚ) (h : I j t) : safe (3+16*(H+1)) t ∧ t.index 15=j ∧ t.index 11=r :=
    ⟨h.1,h.2.1,(h.2.2.2.2.1 11 (by decide)).trans size⟩
  have body (j : ℕ) (hj : j < r) (t : Memory ℚ) (h : I j t) :
      ∃ u k, k ≤ 1 ∧ Block.Eval (safe (3+16*(H+1))) (.op (.sub 13 13 12)) t k u ∧
        I (j+1) (u.putIndex 15 (u.index 15+1)) := by
    obtain ⟨gt,ix,one,val,frame,raw⟩ := h
    let u := t.putData 13 (-((j+1:ℕ):ℚ))
    have sub : t.data 13-t.data 12 = -((j+1:ℕ):ℚ) := by rw [val,one];push_cast;ring
    have gu : safe (3+16*(H+1)) u := Memory.AllData.putData (P := fun q => ratBits q ≤ _) gt 13
      ((scale (j+1) (by omega)).ratBits.trans (by omega))
    have run : Block.Eval (safe (3+16*(H+1))) (.op (.sub 13 13 12)) t 1 u := by
      simpa only [sub] using Block.Eval.op_sub t 13 13 12 gt (by simpa only [sub] using gu)
    refine ⟨u,1,le_rfl,run,gu,by simp [u,ix],by simp [u,one],by simp [u],?_,?_⟩
    · intro i ne
      simp [u,ne,frame i ne]
    · intro i hi
      have ne : i ≠ 13 := by omega
      simpa [u,ne] using raw i hi
  obtain ⟨u,k,hk,run,_,_,one,last,frame,raw⟩ :=
    Block.Eval.forRange_invariant 15 11 r 1 I z c0.safe_end init info body
  exact ⟨u,1+(1+k),by omega,c1.seq (c0.seq run),one,last,frame,raw⟩

theorem execution {n m H : ℕ} (s : Memory ℚ) (hs : safe (3+16*(H+1)) s)
    (dims : s.index 0 = n ∧ s.index 1 = m) (zero : ∀ i, n*m ≤ i → s.data i=0)
    (scale : ∀ j ≤ n+m+2, Height H (-(j:ℚ))) :
    ∃ t k, k ≤ 1000*(n+m+3)^4 ∧ Block.Eval (safe (3+16*(H+1))) boot s k t ∧
      t.index 7 = 2*(n*m)+17 ∧ t.index 8 = t.index 7+n*m ∧ t.index 4 = t.index 8 ∧
      t.index 6 = 2*(n+m+2)+1 ∧ t.index 9 = n ∧ t.index 10 = m ∧
      t.data 12 = 1 ∧ t.data 13 = -((n+m+2:ℕ):ℚ) ∧
      ∀ i < n*m, t.data (t.index 7+i) = s.data i := by
  let env : Fin 2 → ℕ := ![n,m]
  have small : ∀ x ∈ layout, 2 ≤ x.1 ∧ x.1 < 16 := by
    intro x hx
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨p,k,ck,krun,dp,ix⟩ := term_runs env layout small s hs (by
    intro i;fin_cases i <;> first | exact dims.1 | exact dims.2)
  have regs : p.index 2=n*m ∧ p.index 11=n+m+2 ∧ p.index 12=2*(n+m+2)+1 ∧
      p.index 13=(2*(n*m)+16)+1+n*m ∧ p.index 14=2*(n*m)+16 ∧
      p.index 9=n ∧ p.index 10=m := by
    repeat' constructor
    all_goals first | (rw [ix _ (by decide)]; rfl)
  obtain ⟨v2,v11,v12,v13,v14,v9,v10⟩ := regs
  let z := p.putIndex 0 (p.index 14)
  have copy := Block.Eval.op_addrCopy (safe := safe (3+16*(H+1))) p 0 14 krun.safe_end krun.safe_end
  obtain ⟨u,stage,a7,raw,_,frame⟩ := Callable.Boot.scalarStage_spec
    (fun q : ℚ => ratBits q ≤ 3+16*(H+1)) z (2*(n*m)+16) (n*m) copy.safe_end
    (by simp [z,v14]) (by simp [z,v2]) (by omega) (by simpa [z,dp] using zero)
  let u₁ := u.putIndex 8 (u.index 13)
  let u₂ := u₁.putIndex 4 (u₁.index 13)
  let u₃ := u₂.putIndex 6 (u₂.index 12)
  have e₁ := Block.Eval.op_addrCopy (safe := safe (3+16*(H+1))) u 8 13 stage.safe_end stage.safe_end
  have e₂ := Block.Eval.op_addrCopy (safe := safe (3+16*(H+1))) u₁ 4 13 e₁.safe_end e₁.safe_end
  have e₃ := Block.Eval.op_addrCopy (safe := safe (3+16*(H+1))) u₂ 6 12 e₂.safe_end e₂.safe_end
  have set : Block.Eval _ (Block.straight [.addrCopy 8 13,.addrCopy 4 13,.addrCopy 6 12]) u 3 u₃ :=
    e₁.seq (e₂.seq (e₃.seq (.skip e₃.safe_end)))
  obtain ⟨t,l,cl,shift,one,minR,last,raw'⟩ := shift_spec u₃ set.safe_end
    (by simpa [u₃,u₂,u₁,frame 11 (by decide),z] using v11) scale
  refine ⟨t,_,?_,krun.seq (copy.seq (stage.seq (set.seq shift))),?_,?_,?_,?_,?_,?_,one,minR,?_⟩
  · change k+(1+((4+(1+((n*m-1)*7+2)))+(3+l))) ≤ _
    let nCost := 1+(1+(4+(5+4*n)*m))
    let rCost := (1+(1+(2+4*m)))+(1+(2+4*2))
    let capCost := (1+(nCost+(4+(5+4*2)*(n*m))))+(1+(2+4*16))
    let oddCost := (1+(rCost+(4+(5+4*2)*(n+m+2))))+(1+(2+4*1))
    let endCost := (capCost+(1+(2+4*1)))+(nCost+(2+4*(n*m)))
    change k ≤ (nCost+1)+((rCost+1)+((oddCost+1)+((endCost+1)+((capCost+1)+(2+(2+0)))))) at ck
    dsimp [endCost,oddCost,capCost,rCost,nCost] at ck
    have bound := Nat.sub_le (n*m) 1
    ring_nf at ck cl ⊢
    omega
  · simpa [last 7 (by decide),u₃,u₂,u₁] using a7
  · simp [last 8 (by decide),last 7 (by decide),u₃,u₂,u₁,frame 13 (by decide),z,v13,a7]
  · simp [last 4 (by decide),last 8 (by decide),u₃,u₂,u₁]
  · simp [last 6 (by decide),u₃,u₂,u₁,frame 12 (by decide),z,v12]
  · simp [last 9 (by decide),u₃,u₂,u₁,frame 9 (by decide),z,v9]
  · simp [last 10 (by decide),u₃,u₂,u₁,frame 10 (by decide),z,v10]
  · intro i hi
    have bit := raw i hi
    have base : t.index 7 = (2*(n*m)+16)+1 := (last 7 (by decide)).trans (by simpa [u₃,u₂,u₁] using a7)
    simpa [base,raw' _ (show 16 ≤ (2*(n*m)+16)+1+i by omega),u₃,u₂,u₁,z,dp] using bit
end FairDivision.FE.MixedManna.Interval.BivaluedDenseInputRAM
