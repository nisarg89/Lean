import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseAxesRAM
import OAI.Optimization.LinearProgramming.RAM.ArrayFill

/-! Place the two doubled-unary dimension fields just before the signed comparison cells. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedHeaderRAM
open OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM BivaluedDenseAxesRAM

def word (n : ℕ) : List ℚ := List.replicate n 1 ++ List.replicate n 1 ++ [0]
def field (w : ℕ) : Block := .seq (fillBlock 12 4 4 5 w)
  (.seq (fillBlock 12 4 4 5 w) (.seq (.op (.const 11 0)) (.seq (.op (.store 4 11)) (.op (.incr 4 4)))))
def header : Block := .seq (field 9) (field 10)

private theorem ones {B n w : ℕ} (s : Memory ℚ) (hs : safe B s) (room : 16 ≤ s.index 4)
    (one : s.data 12=1) (dim : s.index w=n) (hw : 5 < w) :
    ∃ t, Block.Eval (safe B) (fillBlock 12 4 4 5 w) s (5*n+3) t ∧
      Appends 0 s t (List.replicate n 1) := by
  obtain ⟨t,h,cells,frame,_,cursor,indices⟩ := fillBlock_correct (fun q : ℚ => ratBits q ≤ B)
    s 12 4 4 5 w n (by decide) (by omega) (by omega) dim (by omega) hs
  refine ⟨t,h,⟨by simpa using cursor,?_,?_,?_⟩⟩
  · intro i hi
    simpa [one] using cells i (by simpa using hi)
  · intro i hi
    have h' : 5 < i := hi.resolve_left (Nat.not_lt_zero i)
    exact indices i (by omega) (by omega)
  · intro i _ hi
    exact frame i (by simpa using hi)

private theorem appendZero {B : ℕ} (s : Memory ℚ) (hs : safe B s) (zero : ratBits (0:ℚ) ≤ B)
    (room : 16 ≤ s.index 4) :
    ∃ t, Block.Eval (safe B) (.seq (.op (.const 11 0)) (.seq (.op (.store 4 11)) (.op (.incr 4 4)))) s 3 t ∧
      Appends 0 s t [0] := by
  let a := s.putData 11 0
  let b := a.putData (s.index 4) 0
  let t := b.putIndex 4 (s.index 4+1)
  have sa : safe B a := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) hs _ zero
  have sb : safe B b := Memory.AllData.putData (P:=fun q => ratBits q ≤ B) sa _ zero
  have c : Block.Eval (safe B) (.op (.const 11 0)) s 1 a := .op_const s _ _ hs sa
  have st : Block.Eval (safe B) (.op (.store 4 11)) a 1 b := by
    simpa [a,b] using Block.Eval.op_store a 4 11 sa (by simpa [a,b] using sb)
  have inc : Block.Eval (safe B) (.op (.incr 4 4)) b 1 t := .op_incr b 4 4 sb sb
  refine ⟨t,c.seq (st.seq inc),⟨by simp [t,b,a],?_,?_,?_⟩⟩
  · intro i hi
    have e : i=0 := by simpa using hi
    subst i
    simp [t,b]
  · intro i hi
    have h' : 5 < i := hi.resolve_left (Nat.not_lt_zero i)
    simp [t,b,a,show i ≠ 4 by omega]
  · intro i hi out
    have ne : i ≠ s.index 4 := by simp at out;omega
    simp [t,b,a,ne,show i ≠ 11 by omega]

private theorem field_spec {B n w : ℕ} (s : Memory ℚ) (hs : safe B s) (zero : ratBits (0:ℚ) ≤ B)
    (room : 16 ≤ s.index 4) (one : s.data 12=1) (dim : s.index w=n) (hw : 5 < w) :
    ∃ t, Block.Eval (safe B) (field w) s (10*n+9) t ∧ Appends 0 s t (word n) := by
  obtain ⟨a,first,fa⟩ := ones s hs room one dim hw
  have ra : 16 ≤ a.index 4 := by rw [fa.cursor];omega
  have oa : a.data 12 = 1 := (fa.data 12 (by decide) (Or.inl (by omega))).trans one
  have da : a.index w = n := (fa.indices w (.inr hw)).trans dim
  obtain ⟨b,second,fb⟩ := ones a first.safe_end ra oa da hw
  have rb : 16 ≤ b.index 4 := by rw [fb.cursor];omega
  obtain ⟨t,last,ft⟩ := appendZero b second.safe_end zero rb
  refine ⟨t,?_,(fa.trans (by omega) fb).trans (by omega) ft⟩
  rw [show 10*n+9=(5*n+3)+((5*n+3)+3) by omega]
  exact first.seq (second.seq last)

theorem execution {B n m : ℕ} (s : Memory ℚ) (hs : safe B s) (zero : ratBits (0:ℚ) ≤ B)
    (room : 16 ≤ s.index 4) (one : s.data 12=1) (a : s.index 9=n) (b : s.index 10=m) :
    ∃ t, Block.Eval (safe B) header s (10*(n+m)+18) t ∧
      Appends 0 s t (word n ++ word m) := by
  obtain ⟨u,first,h⟩ := field_spec s hs zero room one a (by decide)
  have roomU : 16 ≤ u.index 4 := by rw [h.cursor];omega
  have oneU : u.data 12=1 := (h.data 12 (by decide) (Or.inl (by omega))).trans one
  obtain ⟨t,second,k⟩ := field_spec u first.safe_end zero roomU oneU ((h.indices 10 (.inr (by decide))).trans b) (by decide)
  refine ⟨t,?_,h.trans (by omega) k⟩
  rw [show 10*(n+m)+18=(10*n+9)+(10*m+9) by omega]
  exact first.seq second

end FairDivision.FE.MixedManna.Interval.BivaluedHeaderRAM
