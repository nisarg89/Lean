import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedNativeController

/-! Prepare the public dimensions and scalar packet for the native stack machine. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedNativePorts
open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Tape RAM.Callable BitRAM
open EF1FPO.V5NativeCallback

def layout (b : ℕ) (hb : 3 ≤ b) : Layout where
  dataLo := b
  send := b
  recv := b
  low := hb
  inputRoom := le_rfl
  ordered := le_rfl
  saved i := i=52 ∨ i=54
  savedStable := by rintro _ (rfl|rfl) <;> decide

def block : Block := .seq (.straight [.addrCopy 52 9,.addrCopy 54 10,.addrCopy sendBaseReg 8,
    .addrCopy recvBaseReg 8,.addrCopy 24 4])
  (.forRange 5 8 (.op (.decr 24 24)))

theorem execution (s : Memory ℚ) (P : ℚ → Prop) (hs : Good P s)
    (b n m k : ℕ) (hb : 3 ≤ b) (start : s.index 8=b) (stop : s.index 4=b+k)
    (hn : s.index 9=n) (hm : s.index 10=m) :
    ∃ t, Block.Eval (Good P) block s (4*b+7) t ∧ t.data=s.data ∧
      t.index 52=n ∧ t.index 54=m ∧ t.index 24=k ∧ Persistent (layout b hb) t t := by
  let a := s.putIndex 52 (s.index 9)
  let c := a.putIndex 54 (a.index 10)
  let d := c.putIndex sendBaseReg (c.index 8)
  let e := d.putIndex recvBaseReg (d.index 8)
  let u := e.putIndex 24 (e.index 4)
  have e₁ := Block.Eval.op_addrCopy (safe:=Good P) s 52 9 hs hs
  have e₂ := Block.Eval.op_addrCopy (safe:=Good P) a 54 10 hs hs
  have e₃ := Block.Eval.op_addrCopy (safe:=Good P) c sendBaseReg 8 hs hs
  have e₄ := Block.Eval.op_addrCopy (safe:=Good P) d recvBaseReg 8 hs hs
  have e₅ := Block.Eval.op_addrCopy (safe:=Good P) e 24 4 hs hs
  have ready : Block.Eval (Good P) (.straight [.addrCopy 52 9,.addrCopy 54 10,.addrCopy sendBaseReg 8,
      .addrCopy recvBaseReg 8,.addrCopy 24 4]) s 5 u :=
    e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (.skip hs)))))
  have ua : u.index 8=b ∧ u.index 24=b+k ∧ u.index 52=n ∧ u.index 54=m ∧
      u.index sendBaseReg=b ∧ u.index recvBaseReg=b := by
    simp [u,e,d,c,a,sendBaseReg,recvBaseReg,start,stop,hn,hm]
  let I (j : ℕ) (v : Memory ℚ) := v.data=s.data ∧ v.index 5=j ∧ v.index 24=b+k-j ∧
    ∀ i, i ≠ 5 → i ≠ 24 → v.index i=u.index i
  have init : I 0 (u.putIndex 5 0) := by
    refine ⟨rfl,by simp,by simp [ua.2.1],fun i h _ => Memory.putIndex_ne _ h _⟩
  have info (j : ℕ) (v : Memory ℚ) (h : I j v) : Good P v ∧ v.index 5=j ∧ v.index 8=b :=
    ⟨fun i => h.1.symm ▸ hs i,h.2.1,(h.2.2.2 8 (by decide) (by decide)).trans ua.1⟩
  have body (j : ℕ) (hj : j<b) (v : Memory ℚ) (h : I j v) :
      ∃ w, Block.Eval (Good P) (.op (.decr 24 24)) v 1 w ∧ I (j+1) (w.putIndex 5 (w.index 5+1)) := by
    let w := v.putIndex 24 (v.index 24-1)
    have sv := (info j v h).1
    refine ⟨w,Block.Eval.op_decr v 24 24 sv sv,h.1,?_,?_,?_⟩
    · simp [w,h.2.1]
    · simp [w,h.2.2.1];omega
    · intro i hi hj;simp [w,hi,hj,h.2.2.2 i hi hj]
  obtain ⟨v,loop,h⟩ := Block.Eval.forRange_invariant_exact (body:=.op (.decr 24 24))
    5 8 b 1 I u hs init info body
  refine ⟨v,?_,h.1,(h.2.2.2 52 (by decide) (by decide)).trans ua.2.2.1,
    (h.2.2.2 54 (by decide) (by decide)).trans ua.2.2.2.1,by rw [h.2.2.1];omega,?_⟩
  · rw [show 4*b+7=5+(b*(1+3)+2) by omega];exact ready.seq loop
  · exact ⟨(h.2.2.2 _ (by decide) (by decide)).trans ua.2.2.2.2.1,
      (h.2.2.2 _ (by decide) (by decide)).trans ua.2.2.2.2.2,fun _ _ => rfl,fun _ _ _ => rfl⟩

end FairDivision.FE.MixedManna.Interval.BivaluedNativePorts
