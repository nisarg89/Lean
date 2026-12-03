import EF1FPO.StronglyPolynomial.GridCell
import EF1FPO.StronglyPolynomial.StrictEvaluator

/-! Supply the strict cutoff's clip bounds, physical headers and rational
budget factor to the instrumented row. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace EF1FPO.StrictStage

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5RivalLevelsRAM (Mem)

def addressOps : List Boot.AddressOp :=
  [.copy 432 558,.copy 136 82,.incr 394 82,.copy 50 554,.copy 52 592,.copy 54 594,
    .copy 56 588,.set 58 1,.copy 60 590,.copy 62 76,.copy 19 700,.copy 23 702,.set 26 0]

def rhoLoops : List IndexShift.Loop := [(434,ShortRows.cursor)]
def final : Block := .straight
  [.load 32 432,.load 23 706,.mul 50 32 23,.copy 52 7,.const 54 0,.copy 56 9,
    .const 58 0,.copy 60 11]
def fragment : Fragment := .seq (.ofBlock (Boot.program addressOps)) <|
  .seq (.ofBlock (IndexShift.block 432 rhoLoops)) <|
  .seq (.ofBlock GridCell.clips) (.ofBlock final)

def indexWrites : List ℕ := [432,434,136,394,50,52,54,56,58,60,62,19,23,26]
def dataWrites : List ℕ := [7,9,11,14,32,23,50,52,54,56,58,60]

structure Setup (m : Mem) (P : ℚ → Prop) (C : ℕ) (q rho lo hi : ℚ) : Prop where
  cap : m.data 64 = C
  query : m.data (m.index 706) = q
  queryHigh : 64 ≤ m.index 706
  weight : m.data (m.index 558+m.index ShortRows.cursor) = rho
  weightHigh : 64 ≤ m.index 558
  clipHigh : 64 ≤ m.index 82
  lower : m.data (m.index 82) = lo
  upper : m.data (m.index 82+1) = hi
  width : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ), P z
  factor : P (rho*q)

structure Packet (m t : Mem) (C : ℕ) (q rho lo hi : ℚ) : Prop where
  goods : t.index 50 = m.index 554
  values : t.index 52 = m.index 592
  marks : t.index 54 = m.index 594
  weight : t.index 56 = m.index 588
  exponent : t.index 58 = 1
  records : t.index 60 = m.index 590
  rivals : t.index 62 = m.index 76
  ordinal : t.index 19 = m.index 700
  mode : t.index 23 = m.index 702
  zero : t.index 26 = 0
  query : t.data 23 = q
  factor : t.data 50 = rho*q
  lower : t.data 52 = lo
  lowerMark : t.data 54 = 0
  upper : t.data 56 = hi
  upperMark : t.data 58 = 0
  sentinel : t.data 60 = -(3*(C : ℚ)+1)
  indexFrame : ∀ j, j ∉ indexWrites → t.index j = m.index j
  dataFrame : ∀ j, j ∉ dataWrites → t.data j = m.data j

theorem run (m : Mem) (P : ℚ → Prop) (C : ℕ) (q rho lo hi : ℚ)
    (safe : m.AllData P) (setup : Setup m P C q rho lo hi) :
    ∃ t, fragment.Run P m (32+4*m.index ShortRows.cursor) t ∧ Packet m t C q rho lo hi := by
  let a := Boot.applyOps addressOps m
  have pre := Boot.ops_spec P addressOps m safe
  have fA (j : ℕ) (h : j ∉ indexWrites) : a.index j = m.index j := by
    simp [indexWrites,not_or] at h
    simp [a,addressOps,Boot.applyOps,Boot.AddressOp.apply,h]
  have ordA : a.index ShortRows.cursor = m.index ShortRows.cursor := fA _ (by decide)
  have place : IndexShift.Layout 432 rhoLoops := by
    refine ⟨by decide,?_⟩
    intro r hr
    have eq : r = ShortRows.cursor := by simpa [IndexShift.sizes,rhoLoops] using hr
    subst r
    decide
  obtain ⟨b,sweep,bd,rhoPtr,bI⟩ := IndexShift.block_run P 432 rhoLoops a place pre.safe_end
  have ptr : b.index 432 = m.index 558+m.index ShortRows.cursor := by
    rw [rhoPtr,show IndexShift.offset a rhoLoops = m.index ShortRows.cursor by
      simp [IndexShift.offset,rhoLoops,ordA]]
    simp [a,addressOps,Boot.applyOps,Boot.AddressOp.apply]
  have dat : b.data = m.data := bd.trans (Boot.ops_data addressOps m)
  have bFrame (r : ℕ) (hr : r ∉ indexWrites) : b.index r = m.index r := by
    apply (bI r _).trans (fA r hr)
    simpa [indexWrites,rhoLoops,IndexShift.counters,not_or] using
      (show r ∉ ([432,434] : List ℕ) from fun h => hr (by simp [indexWrites] at *; tauto))
  have loPtr : b.index 136 = m.index 82 := by
    rw [bI 136 (by decide)]
    simp [a,addressOps,Boot.applyOps,Boot.AddressOp.apply]
  have hiPtr : b.index 394 = m.index 82+1 := by
    rw [bI 394 (by decide)]
    simp [a,addressOps,Boot.applyOps,Boot.AddressOp.apply]
  obtain ⟨u,clips,l,u',floor,ix,df⟩ := GridCell.clips_run b P C sweep.safe_end
    (dat ▸ setup.cap) (by rw [hiPtr]; have := setup.clipHigh; omega) setup.width
  have ulo : u.data 7 = lo := by rw [l,dat,loPtr,setup.lower]
  have uhi : u.data 9 = hi := by rw [u',dat,hiPtr,setup.upper]
  have urho : u.data (u.index 432) = rho := by
    rw [ix,ptr,df _ (by have := setup.weightHigh; simp; omega),dat,setup.weight]
  have uq : u.data (u.index 706) = q := by
    rw [ix,bFrame 706 (by decide),df _ (by have := setup.queryHigh; simp; omega),dat,setup.query]
  let v₁ := u.putData 32 rho
  let v₂ := v₁.putData 23 q
  let v₃ := v₂.putData 50 (rho*q)
  let v₄ := v₃.putData 52 lo
  let v₅ := v₄.putData 54 0
  let v₆ := v₅.putData 56 hi
  let v₇ := v₆.putData 58 0
  let v := v₇.putData 60 (-(3*(C : ℚ)+1))
  have vu : u.AllData P := clips.safe_end
  have s₁ : v₁.AllData P := vu.putData _ (urho ▸ vu (u.index 432))
  have s₂ : v₂.AllData P := s₁.putData _ (uq ▸ vu (u.index 706))
  have s₃ : v₃.AllData P := s₂.putData _ setup.factor
  have s₄ : v₄.AllData P := s₃.putData _ (ulo ▸ vu 7)
  have s₅ : v₅.AllData P := s₄.putData _ (setup.width _ (by simp))
  have s₆ : v₆.AllData P := s₅.putData _ (uhi ▸ vu 9)
  have s₇ : v₇.AllData P := s₆.putData _ (setup.width _ (by simp))
  have sv : v.AllData P := s₇.putData _ (floor ▸ vu 11)
  have f₁ : Block.Eval (Memory.AllData P) (.op (.load 32 432)) u 1 v₁ := by
    simpa only [urho] using Block.Eval.op_load u 32 432 vu (vu.putData _ (vu _))
  have f₂ : Block.Eval (Memory.AllData P) (.op (.load 23 706)) v₁ 1 v₂ := by
    have eq : v₁.data (v₁.index 706) = q := by
      rw [show v₁.index 706 = u.index 706 by rfl,ix,bFrame 706 (by decide)]
      have h : m.index 706 ≠ 32 := by have := setup.queryHigh; omega
      simpa [v₁,ix,bFrame 706 (by decide),h] using uq
    simpa only [eq] using Block.Eval.op_load v₁ 23 706 s₁ (s₁.putData _ (s₁ _))
  have f₃ : Block.Eval (Memory.AllData P) (.op (.mul 50 32 23)) v₂ 1 v₃ := by
    have eq : v₂.data 32*v₂.data 23 = rho*q := by simp [v₂,v₁]
    simpa only [eq] using Block.Eval.op_mul v₂ 50 32 23 s₂ (eq.symm ▸ s₃)
  have f₄ : Block.Eval (Memory.AllData P) (.op (.copy 52 7)) v₃ 1 v₄ := by
    have eq : v₃.data 7 = lo := by simp [v₃,v₂,v₁,ulo]
    simpa only [eq] using Block.Eval.op_copy v₃ 52 7 s₃ (s₃.putData _ (s₃ _))
  have f₅ : Block.Eval (Memory.AllData P) (.op (.const 54 0)) v₄ 1 v₅ := .op_const _ _ _ s₄ s₅
  have f₆ : Block.Eval (Memory.AllData P) (.op (.copy 56 9)) v₅ 1 v₆ := by
    have eq : v₅.data 9 = hi := by simp [v₅,v₄,v₃,v₂,v₁,uhi]
    simpa only [eq] using Block.Eval.op_copy v₅ 56 9 s₅ (s₅.putData _ (s₅ _))
  have f₇ : Block.Eval (Memory.AllData P) (.op (.const 58 0)) v₆ 1 v₇ := .op_const _ _ _ s₆ s₇
  have f₈ : Block.Eval (Memory.AllData P) (.op (.copy 60 11)) v₇ 1 v := by
    have eq : v₇.data 11 = -(3*(C : ℚ)+1) := by simp [v₇,v₆,v₅,v₄,v₃,v₂,v₁,floor]
    simpa only [eq] using Block.Eval.op_copy v₇ 60 11 s₇ (s₇.putData _ (s₇ _))
  have fin : Block.Eval (Memory.AllData P) final u 8 v :=
    f₁.seq (f₂.seq (f₃.seq (f₄.seq (f₅.seq (f₆.seq (f₇.seq (f₈.seq (.skip sv))))))))
  have cost : IndexShift.cost a rhoLoops = 4*m.index ShortRows.cursor+2 := by
    simp [IndexShift.cost,rhoLoops,ordA,Nat.mul_comm]
  have ex := (Fragment.Run.ofBlock pre).seq ((Fragment.Run.ofBlock sweep).seq (clips.seq (Fragment.Run.ofBlock fin)))
  refine ⟨v,ex.mono (by rw [cost]; simp [addressOps]; omega),?_⟩
  have index : v.index = b.index := ix
  constructor
  all_goals try
    rw [index,bI _ (by decide)]
    simp [a,addressOps,Boot.applyOps,Boot.AddressOp.apply]
  all_goals try simp [v,v₇,v₆,v₅,v₄,v₃,v₂,v₁]
  · intro j hj
    rw [ix,bFrame _ hj]
  · intro j hj
    simp only [dataWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    obtain ⟨j7,j9,j11,j14,j32,j23,j50,j52,j54,j56,j58,j60⟩ := hj
    simp [v,v₇,v₆,v₅,v₄,v₃,v₂,v₁,j32,j23,j50,j52,j54,j56,j58,j60,
      df j (by simp [j7,j9,j11,j14]),dat]

end EF1FPO.StrictStage
