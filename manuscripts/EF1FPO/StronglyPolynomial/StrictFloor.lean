import EF1FPO.StronglyPolynomial.DecisionSetupRAM
import EF1FPO.StronglyPolynomial.GridLevelsRAM
import EF1FPO.StronglyPolynomial.IndexShift

/-! Install the strict clip factors with a runtime agent count and a counted
rational power. Reuse the certified power loop at exponent twice that count. -/
set_option autoImplicit false
namespace EF1FPO.StrictFloor

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def start : Block := .seq (.straight [.load 16 560,.mul 17 16 16,.const 18 2])
  (.branch (.scalarLT 17 18) (.op (.copy 17 18)) .skip)

def span : Block := .seq (.op (.addrConst 410 0)) <|
  .seq (IndexShift.block 410 [(416,552)]) (IndexShift.block 410 [(416,552)])

theorem span_run (d : Mem) (n : ℕ) (P : ℚ → Prop) (safe : d.AllData P)
    (count : d.index 552 = n) :
    ∃ t, (Fragment.ofBlock span).Run P d (8*n+5) t ∧ t.index 410 = 2*n ∧
      t.data = d.data ∧ ∀ r, r ≠ 410 → r ≠ 416 → t.index r = d.index r := by
  let a₀ := d.putIndex 410 0
  have init : Block.Eval (Memory.AllData P) (.op (.addrConst 410 0)) d 1 a₀ :=
    .op_addrConst _ _ _ safe safe
  have shift : IndexShift.Layout 410 [(416,552)] := by
    refine ⟨by decide,?_⟩
    intro r h
    have eq : r=552 := by simpa [IndexShift.sizes] using h
    subst r
    decide
  obtain ⟨d₁,increase₁,h₁,s₁,f₁⟩ := IndexShift.block_run P 410 [(416,552)] a₀ shift init.safe_end
  obtain ⟨d₂,increase₂,h₂,s₂,f₂⟩ := IndexShift.block_run P 410 [(416,552)] d₁ shift increase₁.safe_end
  have cnt : a₀.index 552 = n := by simp [a₀,count]
  have cnt₁ : d₁.index 552 = n := (f₁ 552 (by decide)).trans cnt
  have exp : d₂.index 410 = 2*n := by
    simp [s₂,s₁,IndexShift.offset,cnt₁,a₀,count,two_mul]
  have dat : d₂.data = d.data := h₂.trans h₁
  have cost₀ : IndexShift.cost a₀ [(416,552)] = 4*n+2 := by
    simp [IndexShift.cost,cnt,Nat.mul_comm]
  have cost₁ : IndexShift.cost d₁ [(416,552)] = 4*n+2 := by
    simp [IndexShift.cost,cnt₁,Nat.mul_comm]
  have spanRun : (Fragment.ofBlock span).Run P d (1+((4*n+2)+(4*n+2))) d₂ := by
    simpa only [cost₀,cost₁,span] using Fragment.Run.ofBlock (init.seq (increase₁.seq increase₂))
  refine ⟨d₂,spanRun.mono (by omega),exp,dat,?_⟩
  intro r h₁ h₂
  have apart : r ∉ 410 :: IndexShift.counters [(416,552)] := by
    simp [IndexShift.counters,h₁,h₂]
  rw [f₂ r apart,f₁ r apart]
  simp [a₀,h₁]

def finish : Block := .straight
  [.const 18 1,.div 19 18 19,.store 610 19,.incr 418 610,.store 418 18]

def fragment : Fragment := .seq (.ofBlock start) <| .seq (.ofBlock span) <|
  .seq (V5GridLevelsRAM.power 17 19 410) (.ofBlock finish)

structure Arithmetic (P : ℚ → Prop) (n : ℕ) (phi : ℚ) : Prop where
  one : P 1
  two : P 2
  square : P (phi^2)
  powers : ∀ j ≤ 2*n, P (V5DecisionSetupRAM.basis phi ^ j)
  floor : P (V5DecisionSetupRAM.floorValue n phi)

instance : fragment.FixedAccess := by
  unfold fragment V5GridLevelsRAM.power
  infer_instance

theorem run (m : Mem) (n : ℕ) (phi : ℚ) (P : ℚ → Prop)
    (safe : m.AllData P) (values : m.data (m.index 560) = phi) (count : m.index 552 = n)
    (out : 32 ≤ m.index 610) (width : Arithmetic P n phi) :
    ∃ t, fragment.Run P m (16*n+20) t ∧
      t.data (m.index 610) = V5DecisionSetupRAM.floorValue n phi ∧
      t.data (m.index 610+1) = 1 ∧
      (∀ r, r ∉ ([16,17,18,19,m.index 610,m.index 610+1] : List ℕ) → t.data r = m.data r) ∧
      ∀ r, r ∉ ([410,416,418,50] : List ℕ) → t.index r = m.index r := by
  let a := m.putData 16 phi
  let b := a.putData 17 (phi^2)
  let c := b.putData 18 2
  have wa : a.AllData P := safe.putData _ (by rw [← values]; exact safe _)
  have wb : b.AllData P := wa.putData _ width.square
  have wc : c.AllData P := wb.putData _ width.two
  have e₁ : Block.Eval (Memory.AllData P) (.op (.load 16 560)) m 1 a := by
    simpa only [a,values] using Block.Eval.op_load m 16 560 safe (safe.putData _ (safe _))
  have e₂ : Block.Eval (Memory.AllData P) (.op (.mul 17 16 16)) a 1 b := by
    have eq : a.data 16*a.data 16 = phi^2 := by simp [a,pow_two]
    simpa only [b,eq] using Block.Eval.op_mul a 17 16 16 wa (eq.symm ▸ wb)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.const 18 2)) b 1 c := .op_const _ _ _ wb wc
  have boot : Block.Eval (Memory.AllData P) (.straight [.load 16 560,.mul 17 16 16,.const 18 2]) m 3 c :=
    e₁.seq (e₂.seq (e₃.seq (.skip wc)))
  have selection : ∃ d k, k ≤ 3 ∧ Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 17 18) (.op (.copy 17 18)) .skip) c k d ∧
      d.data 17 = V5DecisionSetupRAM.basis phi ∧ d.index = m.index ∧
      ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → d.data j = m.data j := by
    by_cases h : phi^2 < (2:ℚ)
    · let d := c.putData 17 2
      have test : (Cond.scalarLT 17 18).test c = true := by simp [Cond.test,c,b,h]
      have cp : Block.Eval (Memory.AllData P) (.op (.copy 17 18)) c 1 d :=
        by simpa [c,d] using Block.Eval.op_copy c 17 18 wc (wc.putData _ (wc _))
      refine ⟨d,3,le_rfl,.branchTrue test cp,by simp [d,V5DecisionSetupRAM.basis,max_eq_left h.le],rfl,?_⟩
      intro j x y z
      simp [d,c,b,a,x,y,z]
    · have test : (Cond.scalarLT 17 18).test c = false := by simp [Cond.test,c,b,h]
      refine ⟨c,1,by decide,.branchFalse test (.skip wc),?_,rfl,?_⟩
      · simp [c,b,V5DecisionSetupRAM.basis,max_eq_right (le_of_not_gt h)]
      · intro j x y z
        simp [c,b,a,x,y,z]
  obtain ⟨d,k,kt,choose,basis,di,dd⟩ := selection
  have cnt : d.index 552 = n := by rw [di,count]
  obtain ⟨d₂,spanRun,exp,dat,spanFrame⟩ := span_run d n P choose.safe_end cnt
  have ar : ∀ j ≤ 2*n, P (d₂.data 17 ^ j) := by simpa [dat,basis] using width.powers
  obtain ⟨t,rp,prod,pdf,pix⟩ := V5GridLevelsRAM.power_run 17 19 410 (2*n) d₂ P spanRun.safe_end
    (by decide) (by decide) exp ar
  have bPower : t.data 19 = V5DecisionSetupRAM.basis phi^(2*n) := by simpa [dat,basis] using prod
  let B := m.index 610
  have ptr : t.index 610 = B := by
    rw [pix 610 (by decide), spanFrame 610 (by decide) (by decide)]
    simp [B,di]
  have nz : t.data 19 ≠ 0 := by
    rw [bPower]
    apply pow_ne_zero
    exact ne_of_gt ((by norm_num : (0:ℚ) < 2).trans_le (le_max_left _ _))
  let t₁ := t.putData 18 1
  let t₂ := t₁.putData 19 (V5DecisionSetupRAM.floorValue n phi)
  let t₃ := t₂.putData B (V5DecisionSetupRAM.floorValue n phi)
  let t₄ := t₃.putIndex 418 (B+1)
  let u := t₄.putData (B+1) 1
  have wt : t.AllData P := rp.safe_end
  have wt₁ : t₁.AllData P := wt.putData _ width.one
  have wt₂ : t₂.AllData P := wt₁.putData _ width.floor
  have wt₃ : t₃.AllData P := wt₂.putData _ width.floor
  have wu : u.AllData P := wt₃.putData _ width.one
  have f₁' : Block.Eval (Memory.AllData P) (.op (.const 18 1)) t 1 t₁ := .op_const _ _ _ rp.safe_end wt₁
  have f₂' : Block.Eval (Memory.AllData P) (.op (.div 19 18 19)) t₁ 1 t₂ := by
    have eq : t₁.data 18/t₁.data 19 = V5DecisionSetupRAM.floorValue n phi := by
      simp [t₁,V5DecisionSetupRAM.floorValue,bPower,one_div]
    have nonzero : t₁.data 19 ≠ 0 := by simp [t₁,nz]
    simpa only [t₂,eq] using Block.Eval.op_div t₁ 19 18 19 nonzero wt₁ (eq.symm ▸ wt₂)
  have f₃' : Block.Eval (Memory.AllData P) (.op (.store 610 19)) t₂ 1 t₃ := by
    have ix : t₂.index 610 = B := ptr
    have vv : t₂.data 19 = V5DecisionSetupRAM.floorValue n phi := Memory.putData_same _ _ _
    simpa only [ix,vv,t₃] using Block.Eval.op_store t₂ 610 19 wt₂ (wt₂.putData _ (wt₂ _))
  have f₄' : Block.Eval (Memory.AllData P) (.op (.incr 418 610)) t₃ 1 t₄ := by
    simpa only [t₄,show t₃.index 610 = B from ptr] using Block.Eval.op_incr t₃ 418 610 wt₃ (wt₃.putIndex _ _)
  have f₅' : Block.Eval (Memory.AllData P) (.op (.store 418 18)) t₄ 1 u := by
    have ix : t₄.index 418 = B+1 := Memory.putIndex_same _ _ _
    have v : t₄.data 18 = 1 := by simp [t₄,t₃,t₂,t₁,show 18 ≠ B by dsimp [B]; omega]
    simpa only [ix,v,u] using Block.Eval.op_store t₄ 418 18 wt₃ (wt₃.putData _ (wt₃ _))
  have tail : Block.Eval (Memory.AllData P) finish t 5 u :=
    f₁'.seq (f₂'.seq (f₃'.seq (f₄'.seq (f₅'.seq (.skip wu)))))
  have exec := (Fragment.Run.ofBlock (boot.seq choose)).seq (spanRun.seq (rp.seq (Fragment.Run.ofBlock tail)))
  refine ⟨u,exec.mono (by unfold V5GridLevelsRAM.powCost; omega),?_,?_,?_,?_⟩
  · change u.data B = _
    simp [u,t₄,t₃,show B ≠ B+1 by omega]
  · change u.data (B+1) = _
    simp [u]
  · intro r h
    change r ∉ [16,17,18,19,B,B+1] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    obtain ⟨x₁,x₂,x₃,x₄,x₅,x₆⟩ := h
    simp [u,t₄,t₃,t₂,t₁,x₃,x₄,x₅,x₆,pdf r x₄,dat,dd r x₁ x₂ x₃]
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    obtain ⟨x₁,x₂,x₃,x₄⟩ := h
    simp [u,t₄,t₃,t₂,t₁,x₃,pix r x₄,
      spanFrame r x₁ x₂,di]

end EF1FPO.StrictFloor
