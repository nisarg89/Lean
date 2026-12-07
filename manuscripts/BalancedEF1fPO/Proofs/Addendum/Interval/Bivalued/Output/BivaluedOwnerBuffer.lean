import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedOwnerRow
import ArithmeticPrograms.RAM.Allocation.OwnerOutput

/-! Decode marked owner rows into an adjacent scalar buffer without overwriting unread bits. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedOwnerBuffer
open OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM

def layout : EF1FPO.V5OwnerOutputRAM.Layout := ⟨53⟩
def prepare (baseReg : ℕ) : Block :=
  .straight [.addrCopy layout.base baseReg, .addrCopy 7 layout.base, .addrCopy 6 layout.base,
    .incr 6 6, .incr 6 6]
def step : Block := .seq BivaluedOwnerRow.row (.seq (.op (.store 7 0)) (.op (.incr 7 7)))
def block (baseReg : ℕ) : Block := .seq (prepare baseReg) (.forRange 2 54 step)

theorem execution {B n m b baseReg : ℕ} (s : Memory ℚ) (hs : safe B s)
    (hn : 0 < n) (hb : 2 ≤ b) (base : s.index baseReg = b) (agents : s.index 52 = n)
    (items : s.index 54 = m) (small : ∀ k ≤ n, ratBits (k:ℚ) ≤ B)
    (A : Fin m → Fin n)
    (cells : ∀ (g : Fin m) (i : Fin n), s.data (b+4*(g.val*n+i.val)+2) =
      if i.val < (A g).val then 1 else 0) :
    ∃ t, Block.Eval (safe B) (block baseReg) s (7+m*(9*n+8)) t ∧
      t.index layout.base=b ∧ t.index layout.dim=m ∧
      EF1FPO.V5OwnerOutputRAM.buffered layout 1 t A := by
  let p := s.putIndex layout.base (s.index baseReg)
  let q := p.putIndex 7 (p.index layout.base)
  let r := q.putIndex 6 (q.index layout.base)
  let u := r.putIndex 6 (r.index 6+1)
  let v := u.putIndex 6 (u.index 6+1)
  have boot : Block.Eval (safe B) (prepare baseReg) s 5 v := by
    exact (Block.Eval.op_addrCopy s layout.base baseReg hs hs).seq
      ((Block.Eval.op_addrCopy p 7 layout.base hs hs).seq
      ((Block.Eval.op_addrCopy q 6 layout.base hs hs).seq
      ((Block.Eval.op_incr r 6 6 hs hs).seq ((Block.Eval.op_incr u 6 6 hs hs).seq (.skip hs)))))
  let I (j : ℕ) (t : Memory ℚ) := safe B t ∧ t.index 2=j ∧ t.index 52=n ∧ t.index 54=m ∧
    t.index layout.base=b ∧ t.index 7=b+j ∧ t.index 6=b+4*(j*n)+2 ∧
    (∀ g : Fin m, g.val < j → t.data (b+g.val) = ((A g).val:ℚ)) ∧
    (∀ i, b+4*(j*n)+2 ≤ i → t.data i=s.data i)
  have initial : I 0 (v.putIndex 2 0) := by
    refine ⟨hs, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · simp [v,u,r,q,p,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,agents]
    · simp [v,u,r,q,p,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,items]
    · simp [v,u,r,q,p,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,base]
    · simp [v,u,r,q,p,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,base]
    · simp [v,u,r,q,p,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,base,Nat.add_assoc]
    · intro g h; omega
  have info (j : ℕ) (t : Memory ℚ) (h : I j t) : safe B t ∧ t.index 2=j ∧ t.index 54=m :=
    ⟨h.1,h.2.1,h.2.2.2.1⟩
  have advance (j : ℕ) (hj : j < m) (t : Memory ℚ) (h : I j t) :
      ∃ z, Block.Eval (safe B) step t (9*n+5) z ∧ I (j+1) (z.putIndex 2 (z.index 2+1)) := by
    obtain ⟨safeT,idx,nd,md,pb,write,read,done,live⟩ := h
    let g : Fin m := ⟨j,hj⟩
    let owner := (A g).val
    have input (i : ℕ) (hi : i < n) : t.data (t.index 6+4*i) = if i < owner then 1 else 0 := by
      have eq : t.index 6+4*i=b+4*(g.val*n+i)+2 := by rw [read]; dsimp [g]; ring
      rw [eq,live _ (by dsimp [g]; omega)]
      exact cells g ⟨i,hi⟩
    obtain ⟨w,row,val,cursor,frame,idxFrame⟩ :=
      BivaluedOwnerRow.execution t safeT nd (A g).isLt.le (by omega) small input
    have w7 : w.index 7=b+j := (idxFrame 7 (by decide) (by decide)).trans write
    let x := w.putData (w.index 7) (w.data 0)
    let z := x.putIndex 7 (x.index 7+1)
    have safeX : safe B x := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) row.safe_end _ (row.safe_end 0)
    have store : Block.Eval (safe B) (.op (.store 7 0)) w 1 x := .op_store w _ _ row.safe_end safeX
    have incr : Block.Eval (safe B) (.op (.incr 7 7)) x 1 z := .op_incr x _ _ safeX safeX
    refine ⟨z, ?_,safeX,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have e : 9*n+5=(9*n+3)+(1+1) := by omega
      rw [e]; exact row.seq (store.seq incr)
    · simp [z,x,idxFrame 2 (by decide) (by decide),idx]
    · simp [z,x,idxFrame 52 (by decide) (by decide),nd]
    · simp [z,x,idxFrame 54 (by decide) (by decide),md]
    · change (z.putIndex 2 (z.index 2+1)).index 53=b
      simpa [z,x,layout,EF1FPO.V5OwnerOutputRAM.Layout.base,
        idxFrame 53 (by decide) (by decide)] using pb
    · simp [z,x,w7]; omega
    · simp [z,x,cursor,read]; ring
    · intro g' hj'
      change x.data (b+g'.val)=_
      by_cases same : g'.val=j
      · have eq : g'=g := Fin.ext same
        subst g'
        have address : b+g.val=w.index 7 := by simp [g,w7]
        rw [address]
        simp only [x, Memory.putData_same, val]
      · have earlier : g'.val < j := by omega
        have hd : b+g'.val ≠ w.index 7 := by omega
        simp only [x,Memory.putData_ne w hd]
        exact (frame _ (by omega)).trans (done g' earlier)
    · intro i hi
      have grow : j*n ≤ (j+1)*n := Nat.mul_le_mul_right n (by omega)
      have left : j ≤ j*n := Nat.le_mul_of_pos_right j hn
      change x.data i=s.data i
      simp only [x,Memory.putData_ne w (show i ≠ w.index 7 by omega)]
      exact (frame _ (by omega)).trans (live i (by omega))
  obtain ⟨out,loop,ready⟩ := Block.Eval.forRange_invariant_exact (body:=step) 2 54 m (9*n+5)
    I v hs initial info advance
  refine ⟨out,?_,ready.2.2.2.2.1,ready.2.2.2.1,?_⟩
  · rw [show 7+m*(9*n+8)=5+(m*((9*n+5)+3)+2) by ring]
    exact boot.seq loop
  · intro g
    simp only [layout,EF1FPO.V5OwnerOutputRAM.Layout.base,one_mul]
    rw [show out.index 53=b from ready.2.2.2.2.1]
    exact ready.2.2.2.2.2.2.2.1 g g.isLt

end FairDivision.FE.MixedManna.Interval.BivaluedOwnerBuffer
