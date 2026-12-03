import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.ArrayFill
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize
namespace EF1FPO.V5ReplayNormalRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) := ∀ j, ratBits (m.data j) ≤ W
abbrev Outside (b N i : ℕ) := i < b ∨ b+N ≤ i
abbrev IndexFrame (a : ℕ) (m t : Mem) := ∀ j, j < a+6 ∨ a+8 < j → t.index j = m.index j
abbrev DataFrame (s base D : ℕ) (m t : Mem) :=
  ∀ j, (j < s ∨ s+3 < j) → Outside base D j → t.data j = m.data j

def NamesAt {D : ℕ} (a b l : ℕ) (enc : Fin D → ℕ) (xs : List (Fin D)) (m : Mem) : Prop :=
  m.index l = xs.length ∧ a+8 < m.index b ∧
  ∀ j (hj : j < xs.length), m.index (m.index b+j) = enc xs[j]

def MapAt {D : ℕ} (a base : ℕ) (enc : Fin D → ℕ) (m : Mem) : Prop :=
  ∀ i : Fin D, a+8 < enc i ∧ m.index (enc i) = base+i.val

def delta (positive : Bool) (n : ℕ) : ℤ := if positive then n else -(n : ℤ)
def difference {D : ℕ} (xs ys : List (Fin D)) (i : Fin D) : ℤ := (xs.count i : ℤ)-(ys.count i : ℤ)
def remember (old x : ℤ) : ℤ := if x=0 then old else x
def top (xs : List ℤ) : ℤ := xs.foldl remember 0

def visit (s a : ℕ) (positive : Bool) : Block := Block.straight
  [.addrLoad (a+8) (a+6), .addrLoad (a+8) (a+8), .load s (a+8),
    (if positive then .add s s (s+1) else .sub s s (s+1)), .store (a+8) s, .incr (a+6) (a+6)]
def scan (s a b l : ℕ) (positive : Bool) : Block := .seq (.op (.addrCopy (a+6) b))
  (.forRange (a+7) l (visit s a positive))
def keep (s : ℕ) : Block := .branch (.scalarLT s (s+2)) (.op (.copy (s+3) s))
  (.branch (.scalarLT (s+2) s) (.op (.copy (s+3) s)) .skip)
def topBody (s a : ℕ) : Block := .seq (.op (.load s (a+6))) (.seq (keep s) (.op (.incr (a+6) (a+6))))
def topScan (s a b d : ℕ) : Block := .seq (.op (.const (s+3) 0))
  (.seq (.op (.addrCopy (a+6) b)) (.forRange (a+7) d (topBody s a)))
def block (s a b d : ℕ) : Block := .seq (Block.straight [.const (s+1) 1,.const (s+2) 0])
  (.seq (fillBlock (s+2) b (a+6) (a+7) d) (.seq (scan s a a (a+1) true)
    (.seq (scan s a (a+2) (a+3) false) (topScan s a b d))))
def fragment (s a b d : ℕ) : Fragment := .ofBlock (block s a b d)
def orientBody (s a : ℕ) : Block := Block.straight
  [.load s (a+6), .mul s s (s+5), .store (a+6) s, .incr (a+6) (a+6)]
def orient (s a b d : ℕ) : Block := .seq (.op (.addrCopy (a+6) b)) (.forRange (a+7) d (orientBody s a))
def orientFragment (s a b d : ℕ) : Fragment := .ofBlock (orient s a b d)

open Block.Eval

private theorem put_safe {W : ℕ} {m : Mem} (h : Safe W m) (i : ℕ) {q : ℚ}
    (hq : ratBits q ≤ W) : Safe W (m.putData i q) := by
  intro j
  by_cases e : j=i
  · simpa [e] using hq
  · rw [Memory.putData_ne _ e]
    exact h j

private theorem signed_bits {H : ℕ} {z : ℤ} (h : z.natAbs ≤ 2^H) : ratBits (z:ℚ) ≤ 3+2*H := by
  apply Height.ratBits
  exact ⟨by simpa using h, by simpa using Nat.one_le_pow H 2 (by decide)⟩

private theorem abs_delta (p : Bool) (n : ℕ) : (delta p n).natAbs = n := by cases p <;> simp [delta]

private theorem prefix_bound {D : ℕ} (xs : List (Fin D)) (j : ℕ) (i : Fin D) :
    (xs.take j).count i ≤ j := List.count_le_length.trans (by simp)

private theorem prefix_count {D : ℕ} (xs : List (Fin D)) {j : ℕ} (hj : j<xs.length) (i : Fin D) :
    (xs.take (j+1)).count i = (xs.take j).count i + if xs[j]=i then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hj,List.count_append,List.count_singleton]
  simp

private theorem names_frame {D a b l : ℕ} {enc : Fin D→ℕ} {xs : List (Fin D)} {m t : Mem}
    (hn : NamesAt a b l enc xs m) (hb : b<a+6 ∨ a+8<b) (hl : l<a+6 ∨ a+8<l)
    (h : IndexFrame a m t) : NamesAt a b l enc xs t := by
  obtain ⟨hn,hb',hs⟩ := hn
  refine ⟨(h l hl).trans hn, by rw [h b hb]; exact hb', ?_⟩
  intro j hj
  rw [h b hb, h _ (Or.inr (by omega))]
  exact hs j hj

private theorem map_frame {D a base : ℕ} {enc : Fin D→ℕ} {m t : Mem}
    (hm : MapAt a base enc m) (hf : IndexFrame a m t) : MapAt a base enc t :=
  fun i => ⟨(hm i).1,(hf _ (Or.inr (hm i).1)).trans (hm i).2⟩

set_option maxHeartbeats 800000 in
private theorem scan_correct {D : ℕ} (s a b l base B H W : ℕ) (positive : Bool)
    (enc : Fin D → ℕ) (xs : List (Fin D)) (v : Fin D → ℤ) (m : Mem)
    (hm : Safe W m) (hl : l<a+6 ∨ a+8<l) (hbase : s+5<base)
    (hn : NamesAt a b l enc xs m) (hmap : MapAt a base enc m) (hone : m.data (s+1)=1)
    (hv : ∀ i : Fin D, m.data (base+i.val)=(v i : ℚ)) (hB : ∀ i, (v i).natAbs≤B)
    (hcap : B+xs.length ≤ 2^H) (hw : 3+2*H≤W) :
    ∃ t, Block.Eval (Safe W) (scan s a b l positive) m (9*xs.length+3) t ∧
      (∀ i : Fin D, t.data (base+i.val) = ((v i+delta positive (xs.count i) : ℤ) : ℚ)) ∧
      IndexFrame a m t ∧ (∀ i, i ≠ s → Outside base D i → t.data i=m.data i) := by
  obtain ⟨hL,hB',hr⟩ := hn
  let V (j : ℕ) (i : Fin D) := v i + delta positive ((xs.take j).count i)
  let I (j : ℕ) (x : Mem) := Safe W x ∧ x.index (a+7)=j ∧ x.index (a+6)=m.index b+j ∧
    IndexFrame a m x ∧ (∀ i, i ≠ s → Outside base D i → x.data i=m.data i) ∧
    ∀ i : Fin D, x.data (base+i.val) = (V j i : ℚ)
  let z := m.putIndex (a+6) (m.index b)
  have hinit : I 0 (z.putIndex (a+7) 0) := by
    refine ⟨hm,by simp,by simp [z],?_,fun _ _ _ => rfl,?_⟩
    · intro i hi
      simp only [z,Memory.putIndex_ne _ (show i ≠ a+7 by omega),Memory.putIndex_ne _ (show i ≠ a+6 by omega)]
    · intro i
      simpa [z,V,delta] using hv i
  obtain ⟨t,rt,_,_,_,hif,hdf,hV⟩ := forRange_invariant_exact (body := visit s a positive)
    (a+7) l xs.length 6 I z hm hinit (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.1 l hl).trans hL⟩) (by
      intro j hj x ⟨sx,ix,px,xf,xd,xv⟩
      let i := xs[j]
      let addr := enc i
      let dst := base+i.val
      have haddr : x.index (x.index (a+6)) = addr := by rw [px,xf _ (Or.inr (by omega)),hr j hj]
      have hdst : x.index addr = dst := (xf _ (Or.inr (hmap i).1)).trans (hmap i).2
      let x₁ := x.putIndex (a+8) addr
      let x₂ := x₁.putIndex (a+8) dst
      have rx₁ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+6))) x 1 x₁ := by
        simpa only [haddr] using op_addrLoad (safe := Safe W) x (a+8) (a+6) sx sx
      have he₂ : x₁.index (x₁.index (a+8)) = dst := by
        have hh : addr ≠ a+8 := ne_of_gt (hmap i).1
        simp only [x₁,Memory.putIndex_same,Memory.putIndex_ne _ hh,hdst]
      have rx₂ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+8))) x₁ 1 x₂ := by
        simpa only [he₂] using op_addrLoad (safe := Safe W) x₁ (a+8) (a+8) sx sx
      have hget : x₂.data (x₂.index (a+8)) = (V j i : ℚ) := by
        simpa [x₂,x₁,dst] using xv i
      let x₃ := x₂.putData s (V j i : ℚ)
      have sx₃ : Safe W x₃ := put_safe sx s (by rw [← hget]; exact sx _)
      have rx₃ : Block.Eval (Safe W) (.op (.load s (a+8))) x₂ 1 x₃ := by
        have h := op_load x₂ s (a+8) (show Safe W x₂ from sx) (by rw [hget]; exact sx₃)
        simpa only [hget] using h
      have h1 : x₃.data (s+1) = 1 := by
        have hx : x.data (s+1) = 1 := (xd _ (by omega) (Or.inl (by omega))).trans hone
        simp [x₃,x₂,x₁,hx]
      have hNext : ∀ i' : Fin D, V (j+1) i' = V j i' + (if i=i' then delta positive 1 else 0) := by
        intro i'
        change v i' + delta positive ((xs.take (j+1)).count i') = _
        rw [prefix_count xs hj]
        cases positive <;> by_cases he : i=i' <;> simp [V,delta,i,he] <;> ring
      have hinc : (V (j+1) i : ℚ) = (V j i : ℚ) + (delta positive 1 : ℚ) := by rw [hNext]; simp
      let x₄ := x₃.putData s (V (j+1) i : ℚ)
      have hsmall : (V (j+1) i).natAbs ≤ 2^H := by
        dsimp only [V]
        have h := Int.natAbs_add_le (v i) (delta positive ((xs.take (j+1)).count i))
        rw [abs_delta] at h
        have hc : (xs.take (j+1)).count i ≤ xs.length := List.count_le_length.trans (by simp)
        exact h.trans ((Nat.add_le_add (hB i) hc).trans hcap)
      have sx₄ : Safe W x₄ := put_safe sx₃ s ((signed_bits hsmall).trans hw)
      have h3 : x₃.data s=(V j i : ℚ) := by simp [x₃]
      have rx₄ : Block.Eval (Safe W) (.op (if positive then .add s s (s+1) else .sub s s (s+1))) x₃ 1 x₄ := by
        cases positive with
        | false =>
          have he : x₃.data s - x₃.data (s+1) = (V (j+1) i : ℚ) := by
            rw [h3,h1,hinc]
            simp [delta,sub_eq_add_neg]
          have rr := op_sub x₃ s s (s+1) sx₃ (by rw [he]; exact sx₄)
          simpa [he] using rr
        | true =>
          have he : x₃.data s + x₃.data (s+1) = (V (j+1) i : ℚ) := by
            rw [h3,h1,hinc]
            simp [delta]
          have rr := op_add x₃ s s (s+1) sx₃ (by rw [he]; exact sx₄)
          simpa [he] using rr
      have haddr₄ : x₄.index (a+8) = dst := by simp [x₄,x₃,x₂]
      let x₅ := x₄.putData dst (V (j+1) i : ℚ)
      have sx₅ : Safe W x₅ := put_safe sx₄ dst ((signed_bits hsmall).trans hw)
      have rx₅ : Block.Eval (Safe W) (.op (.store (a+8) s)) x₄ 1 x₅ := by
        have he : x₄.data s = (V (j+1) i : ℚ) := by simp [x₄]
        have rr := op_store x₄ (a+8) s sx₄ (by rw [haddr₄,he]; exact sx₅)
        simpa only [haddr₄,he] using rr
      let out := x₅.putIndex (a+6) (x₅.index (a+6)+1)
      have rx₆ := op_incr (safe:=Safe W) x₅ (a+6) (a+6) sx₅ sx₅
      refine ⟨out,rx₁.seq (rx₂.seq (rx₃.seq (rx₄.seq (rx₅.seq (rx₆.seq (.skip (show Safe W out from sx₅))))))),
        sx₅,by simp [out,x₅,x₄,x₃,x₂,x₁,ix],by simp [out,x₅,x₄,x₃,x₂,x₁,px,Nat.add_assoc],?_,?_,?_⟩
      · intro h hh
        simp only [out,x₅,x₄,x₃,x₂,x₁,Memory.putIndex_ne _ (show h ≠ a+7 by omega),
          Memory.putIndex_ne _ (show h ≠ a+6 by omega), Memory.putIndex_ne _ (show h ≠ a+8 by omega),
          Memory.putData_index,xf h hh]
      · intro h hs ho
        have hd : h ≠ dst := by dsimp [dst]; omega
        simp only [out,x₅,x₄,x₃,x₂,x₁,Memory.putIndex_data,Memory.putData_ne _ hd,Memory.putData_ne _ hs,xd h hs ho]
      · intro z
        by_cases h : i=z
        · subst z; simp [out,x₅,dst]
        · have hne : base+z.val ≠ dst := by dsimp [dst]; intro q; exact h (Fin.val_injective (by omega)).symm
          have hns : base+z.val ≠ s := by omega
          simp only [out,x₅,x₄,x₃,x₂,x₁,Memory.putIndex_data,Memory.putData_ne _ hne,
            Memory.putData_ne _ hns,xv z,hNext,ite_eq_right h,add_zero])
  refine ⟨t,?_,?_ ,hif,hdf⟩
  · have rc := op_addrCopy m (a+6) b hm hm
    rw [show 9*xs.length+3 = 1+(xs.length*(6+3)+2) by omega]
    exact rc.seq rt
  · intro i
    simpa [V] using hV i

private theorem keep_correct (s W : ℕ) (m : Mem) (x old : ℤ)
    (hm : Safe W m) (hx : m.data s=(x:ℚ)) (ho : m.data (s+3)=(old:ℚ)) (hz : m.data (s+2)=0) :
    ∃ u k, k≤4 ∧ Block.Eval (Safe W) (keep s) m k u ∧
      u.data (s+3)=(remember old x : ℚ) ∧ u.index=m.index ∧
      (∀ j, j ≠ s+3 → u.data j=m.data j) := by
  let u := m.putData (s+3) (m.data s)
  have hu : Safe W u := put_safe hm _ (hm s)
  have run := op_copy m (s+3) s hm hu
  rcases lt_trichotomy x 0 with h | h | h
  · have hq : (x:ℚ) < 0 := by exact_mod_cast h
    have ht : (Cond.scalarLT s (s+2)).test m = true := by simp [Cond.test,hx,hz,hq]
    exact ⟨u,3,by decide,.branchTrue ht run,by simp [u,hx,remember,h.ne],rfl,
      fun j h => Memory.putData_ne _ h _⟩
  · subst x
    have h₁ : (Cond.scalarLT s (s+2)).test m = false := by simp [Cond.test,hx,hz]
    have h₂ : (Cond.scalarLT (s+2) s).test m = false := by simp [Cond.test,hx,hz]
    exact ⟨m,2,by decide,.branchFalse h₁ (.branchFalse h₂ (.skip hm)),by simpa [remember] using ho,rfl,
      fun _ _ => rfl⟩
  · have hq : (0:ℚ) < (x:ℚ) := by exact_mod_cast h
    have h₁ : (Cond.scalarLT s (s+2)).test m = false := by simp [Cond.test,hx,hz,hq.not_gt]
    have h₂ : (Cond.scalarLT (s+2) s).test m = true := by simp [Cond.test,hx,hz,hq]
    exact ⟨u,4,le_rfl,.branchFalse h₁ (.branchTrue h₂ run),by simp [u,hx,remember,h.ne'],rfl,
      fun j h => Memory.putData_ne _ h _⟩

set_option maxHeartbeats 700000 in
private theorem top_correct {D : ℕ} (s a b d W : ℕ) (v : Fin D→ℤ) (m : Mem)
    (hm : Safe W m) (hd : d<a+6 ∨ a+8<d) (hD : m.index d=D) (hbase : s+5 < m.index b)
    (hw : 3≤W) (hz : m.data (s+2)=0) (hv : ∀ i : Fin D, m.data (m.index b+i.val)=(v i:ℚ)) :
    ∃ t k, k≤9*D+4 ∧ Block.Eval (Safe W) (topScan s a b d) m k t ∧
      t.data (s+3)=(top (List.ofFn v):ℚ) ∧ IndexFrame a m t ∧
      (∀ i, i≠s → i≠s+3 → t.data i=m.data i) := by
  let s₁ := m.putData (s+3) 0
  let s₂ := s₁.putIndex (a+6) (m.index b)
  have hs : Safe W s₁ := put_safe hm _ ((show ratBits (0:ℚ)≤3 by decide).trans hw)
  let I (j : ℕ) (t : Mem) := Safe W t ∧ t.index (a+7)=j ∧ t.index (a+6)=m.index b+j ∧
    IndexFrame a m t ∧ (∀ i, i≠s → i≠s+3 → t.data i=m.data i) ∧
    t.data (s+3)=(top ((List.ofFn v).take j):ℚ)
  have hi : I 0 (s₂.putIndex (a+7) 0) := by
    refine ⟨hs,by simp,by simp [s₂],?_,?_,by simp [s₂,s₁,top]⟩
    · intro i hi
      simp only [s₂,s₁,Memory.putIndex_ne _ (show i≠a+7 by omega),Memory.putIndex_ne _ (show i≠a+6 by omega),Memory.putData_index]
    · intro i _ h
      simp only [s₂,s₁,Memory.putIndex_data,Memory.putData_ne _ h]
  obtain ⟨t,k,hk,rt,_,_,_,hif,hdf,hv'⟩ := forRange_invariant (body:=topBody s a) (a+7) d D 6 I s₂ hs hi
    (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.1 d hd).trans hD⟩) (by
      intro j hj x ⟨hx,hix,hptr,hxf,hxd,hh⟩
      let fj : Fin D := ⟨j,hj⟩
      have hget : x.data (x.index (a+6))=(v fj : ℚ) := by
        rw [hptr,hxd _ (by omega) (by omega)]
        exact hv fj
      let u := x.putData s (v fj : ℚ)
      have hu : Safe W u := put_safe hx s (by rw [← hget]; exact hx _)
      have rd : Block.Eval (Safe W) (.op (.load s (a+6))) x 1 u := by
        have rr := op_load x s (a+6) hx (by rw [hget]; exact hu)
        simpa only [hget] using rr
      have huz : u.data (s+2)=0 := by
        rw [show u.data (s+2)=x.data (s+2) from Memory.putData_ne _ (by omega) _, hxd _ (by omega) (by omega), hz]
      obtain ⟨w,c,hc,rw',hval,hwI,hwF⟩ := keep_correct s W u (v fj) (top ((List.ofFn v).take j)) hu
        (by simp [u]) (by simpa [u] using hh) huz
      let out := w.putIndex (a+6) (w.index (a+6)+1)
      have rinc := op_incr (safe:=Safe W) w (a+6) (a+6) rw'.safe_end rw'.safe_end
      refine ⟨out,1+(c+1),by omega,rd.seq (rw'.seq rinc),rw'.safe_end,by simp [out,hwI,u,hix],
        by simp [out,hwI,u,hptr,Nat.add_assoc],?_,?_,?_⟩
      · intro i hi
        simp only [out,Memory.putIndex_ne _ (show i≠a+7 by omega),Memory.putIndex_ne _ (show i≠a+6 by omega),
          hwI,u,Memory.putData_index,hxf i hi]
      · intro i h₁ h₂
        simp only [out,Memory.putIndex_data,hwF i h₂,u,Memory.putData_ne _ h₁,hxd i h₁ h₂]
      · have hl : j < (List.ofFn v).length := by simpa using hj
        simp only [out,Memory.putIndex_data,hval,top,List.take_succ_eq_append_getElem hl,List.foldl_append,
          List.foldl_cons,List.foldl_nil,List.getElem_ofFn,fj])
  have r₁ := op_const m (s+3) 0 hm hs
  have r₂ : Block.Eval (Safe W) (.op (.addrCopy (a+6) b)) s₁ 1 s₂ := op_addrCopy s₁ (a+6) b hs hs
  refine ⟨t,1+(1+k),by omega,r₁.seq (r₂.seq rt),?_,hif,hdf⟩
  rwa [List.take_of_length_le (by simp)] at hv'
theorem block_correct {D : ℕ} (s a b d M H W : ℕ) (enc : Fin D → ℕ) (xs ys : List (Fin D)) (m : Mem)
    (hm : Safe W m) (hb : b < a+6 ∨ a+8 < b) (hd : d < a+6 ∨ a+8 < d)
    (hD : m.index d = D) (hbase : s+5 < m.index b) (hmap : MapAt a (m.index b) enc m)
    (hx : NamesAt a a (a+1) enc xs m) (hy : NamesAt a (a+2) (a+3) enc ys m)
    (hM : xs.length+ys.length ≤ M) (hh : M ≤ 2^H) (hw : 3+2*H ≤ W) :
    ∃ t k, Block.Eval (Safe W) (block s a b d) m k t ∧ k ≤ 14*D+9*M+15 ∧
      (∀ i : Fin D, t.data (m.index b+i.val) = (difference xs ys i : ℚ)) ∧
      t.data (s+3) = (top (List.ofFn (difference xs ys)) : ℚ) ∧ IndexFrame a m t ∧ DataFrame s (m.index b) D m t := by
  let B := m.index b
  let s₁ := m.putData (s+1) 1
  let s₂ := s₁.putData (s+2) 0
  have hs₁ : Safe W s₁ := put_safe hm _ ((show ratBits (1:ℚ)≤3 by decide).trans (by omega))
  have hs₂ : Safe W s₂ := put_safe hs₁ _ ((show ratBits (0:ℚ)≤3 by decide).trans (by omega))
  have boot : Block.Eval (Safe W) (Block.straight [.const (s+1) 1,.const (s+2) 0]) m 2 s₂ :=
    (op_const m (s+1) 1 hm hs₁).seq ((op_const s₁ (s+2) 0 hs₁ hs₂).seq (.skip hs₂))
  have iz : IndexFrame a m s₂ := fun _ _ => rfl
  have hblank : s₂.data (s+2)=0 := by simp [s₂]
  have hone : s₂.data (s+1)=1 := by simp [s₂,s₁]
  obtain ⟨u,ru,hv,hf,_,_,hi⟩ := fillBlock_correct (fun q : ℚ => ratBits q ≤ W) s₂ (s+2) b (a+6) (a+7) d D
    (by omega) (by omega) (by omega) hD (show s+2 < s₂.index b by exact lt_trans (by omega : s+2<s+5) hbase) hs₂
  have hi' : IndexFrame a m u := fun j hj => hi j (by omega) (by omega)
  have hu1 : u.data (s+1)=1 := (hf _ (Or.inl (by change s+1<B; dsimp [B]; omega))).trans hone
  have huz : u.data (s+2)=0 := (hf _ (Or.inl (by change s+2<B; dsimp [B]; omega))).trans hblank
  have hv0 (i : Fin D) : u.data (B+i.val)=((0:ℤ):ℚ) := by
    have h := hv i.val i.isLt
    change u.data (B+i.val)=s₂.data (s+2) at h
    simpa [hblank] using h
  obtain ⟨v,rv,hpos,hvi,hvf⟩ := scan_correct s a a (a+1) B 0 H W true enc xs (fun _=>0) u
    ru.safe_end (Or.inl (by omega)) hbase (names_frame hx (Or.inl (by omega)) (Or.inl (by omega)) hi')
    (map_frame hmap hi') hu1 hv0 (by simp) (by omega) hw
  have hvi' : IndexFrame a m v := fun j hj => (hvi j hj).trans (hi' j hj)
  have hv1 : v.data (s+1)=1 := (hvf _ (by omega) (Or.inl (by dsimp [B]; omega))).trans hu1
  have hvz : v.data (s+2)=0 := (hvf _ (by omega) (Or.inl (by dsimp [B]; omega))).trans huz
  have hpos' (i : Fin D) : v.data (B+i.val)=((xs.count i : ℤ):ℚ) := by simpa [delta] using hpos i
  obtain ⟨w,rw',hneg,hwi,hwf⟩ := scan_correct s a (a+2) (a+3) B xs.length H W false enc ys
    (fun i=> (xs.count i : ℤ)) v rv.safe_end (Or.inl (by omega)) hbase
    (names_frame hy (Or.inl (by omega)) (Or.inl (by omega)) hvi') (map_frame hmap hvi') hv1 hpos'
    (fun i => by simpa using (List.count_le_length (a:=i) (l:=xs))) (hM.trans hh) hw
  have hwi' : IndexFrame a m w := fun j hj => (hwi j hj).trans (hvi' j hj)
  have hwb : w.index b=B := hwi' b hb
  have hwz : w.data (s+2)=0 := (hwf _ (by omega) (Or.inl (by dsimp [B]; omega))).trans hvz
  have hrow (i : Fin D) : w.data (B+i.val)=(difference xs ys i : ℚ) := by simpa [difference,delta,sub_eq_add_neg] using hneg i
  obtain ⟨t,k,hk,rt,htop,hti,htf⟩ := top_correct s a b d W (difference xs ys) w rw'.safe_end hd
    ((hwi' d hd).trans hD) (by rw [hwb]; exact hbase) (by omega) hwz (fun i => by rw [hwb]; exact hrow i)
  have r : Block.Eval (Safe W) (block s a b d) m
      (2+((5*D+3)+((9*xs.length+3)+((9*ys.length+3)+k)))) t :=
    boot.seq (ru.seq (rv.seq (rw'.seq rt)))
  refine ⟨t,_,r,by omega,?_,htop,(fun j hj => (hti j hj).trans (hwi' j hj)),?_⟩
  · intro i
    exact (htf _ (by dsimp [B]; omega) (by dsimp [B]; omega)).trans (hrow i)
  · intro j hs hb'
    have hf' : Outside B D j := hb'
    rw [htf j (by omega) (by omega),hwf j (by omega) hf',hvf j (by omega) hf',hf j hb']
    simp only [s₂,s₁,Memory.putData_ne _ (show j ≠ s+2 by omega),Memory.putData_ne _ (show j ≠ s+1 by omega)]

set_option maxHeartbeats 650000 in
theorem orient_eval_correct {D : ℕ} (s a b d H W : ℕ) (v : Fin D → ℤ) (ε : ℤ) (m : Mem)
    (hm : Safe W m) (hb : b < a+6 ∨ a+8 < b) (hd : d < a+6 ∨ a+8 < d)
    (hD : m.index d = D) (hbase : s+5 < m.index b) (he : ε = 1 ∨ ε = -1)
    (htag : m.data (s+5) = (ε : ℚ)) (hV : ∀ i : Fin D, m.data (m.index b+i.val) = (v i : ℚ))
    (hh : ∀ i, (v i).natAbs ≤ 2^H) (hw : 3+2*H ≤ W) :
    ∃ t k, Block.Eval (Safe W) (orient s a b d) m k t ∧ k ≤ 7*D+3 ∧
      (∀ i : Fin D, t.data (m.index b+i.val) = ((ε*v i : ℤ) : ℚ)) ∧ IndexFrame a m t ∧
      (∀ i, i ≠ s → Outside (m.index b) D i → t.data i = m.data i) := by
  let B := m.index b
  let I (j : ℕ) (x : Mem) := Safe W x ∧ x.index (a+7)=j ∧ x.index (a+6)=B+j ∧
    IndexFrame a m x ∧ (∀ i, i≠s → Outside B D i → x.data i=m.data i) ∧
    ∀ i : Fin D, x.data (B+i.val)=((if i.val<j then ε*v i else v i : ℤ):ℚ)
  let z := m.putIndex (a+6) B
  have hinit : I 0 (z.putIndex (a+7) 0) := by
    refine ⟨hm,by simp,by simp [z],?_,fun _ _ _=>rfl,fun i=>by simpa [z,B] using hV i⟩
    intro j hj
    simp only [z,Memory.putIndex_ne _ (show j≠a+7 by omega),Memory.putIndex_ne _ (show j≠a+6 by omega)]
  obtain ⟨t,rt,_,_,_,hti,htf,ht⟩ := forRange_invariant_exact (body:=orientBody s a) (a+7) d D 4 I z hm hinit
    (fun _ _ hx => ⟨hx.1,hx.2.1,(hx.2.2.2.1 d hd).trans hD⟩) (by
      intro j hj x ⟨hx,hix,hptr,hxf,hxd,hv⟩
      let i : Fin D := ⟨j,hj⟩
      have hraw : x.data (x.index (a+6))=(v i:ℚ) := by
        rw [hptr]; simpa [i] using hv i
      let u := x.putData s (v i:ℚ)
      have hu : Safe W u := put_safe hx _ ((signed_bits (hh i)).trans hw)
      have ru : Block.Eval (Safe W) (.op (.load s (a+6))) x 1 u := by
        have rr := op_load x s (a+6) hx (by rw [hraw]; exact hu)
        simpa only [hraw] using rr
      let q := (ε*v i : ℤ)
      let v₁ := u.putData s (q:ℚ)
      have hq : q.natAbs≤2^H := by
        dsimp only [q]
        rcases he with he | he <;> simp [he,hh i]
      have hv₁ : Safe W v₁ := put_safe hu _ ((signed_bits hq).trans hw)
      have heq : u.data s*u.data (s+5)=(q:ℚ) := by
        have hz := (hxd (s+5) (by omega) (Or.inl (by dsimp [B]; omega))).trans htag
        simp [u,hz,q,mul_comm]
      have rp : Block.Eval (Safe W) (.op (.mul s s (s+5))) u 1 v₁ := by
        have rr := op_mul u s s (s+5) hu (by rw [heq]; exact hv₁)
        simpa only [heq] using rr
      let w := v₁.putData (x.index (a+6)) (q:ℚ)
      have hw' : Safe W w := put_safe hv₁ _ ((signed_bits hq).trans hw)
      have hr : Block.Eval (Safe W) (.op (.store (a+6) s)) v₁ 1 w := by
        have h : v₁.data s=(q:ℚ) := by simp [v₁]
        have hidx : v₁.index (a+6)=x.index (a+6) := rfl
        have rr := op_store v₁ (a+6) s hv₁ (by rw [h,hidx]; exact hw')
        simpa only [h,hidx] using rr
      let out := w.putIndex (a+6) (w.index (a+6)+1)
      have ri := op_incr (safe:=Safe W) w (a+6) (a+6) hw' hw'
      refine ⟨out,ru.seq (rp.seq (hr.seq (ri.seq (.skip (show Safe W out from hw'))))),hw',
        by simp [out,w,v₁,u,hix],by simp [out,w,v₁,u,hptr,Nat.add_assoc],?_,?_,?_⟩
      · intro j hj
        simp only [out,w,v₁,u,Memory.putIndex_ne _ (show j≠a+7 by omega),Memory.putIndex_ne _ (show j≠a+6 by omega),
          Memory.putData_index,hxf j hj]
      · intro k hn ho
        have he' : k ≠ x.index (a+6) := by rw [hptr]; omega
        simp only [out,w,v₁,u,Memory.putIndex_data,Memory.putData_ne _ he',Memory.putData_ne _ hn,hxd k hn ho]
      · intro k
        by_cases he : k=i
        · subst k
          have hi' : i.val<j+1 := by simp [i]
          simp [out,w,hptr,q,i]
        · have hv' : k.val≠j := fun h => he (Fin.val_injective h)
          have he' : B+k.val≠x.index (a+6) := by rw [hptr]; omega
          have hs : B+k.val≠s := by dsimp [B]; omega
          have hc : k.val<j+1 ↔ k.val<j := by omega
          simp only [out,w,v₁,u,Memory.putIndex_data,Memory.putData_ne _ he',Memory.putData_ne _ hs,hv k,hc])
  have rc := op_addrCopy (safe:=Safe W) m (a+6) b hm hm
  exact ⟨t,1+(D*(4+3)+2),rc.seq rt,by omega,fun i => by simpa [B,i.isLt] using ht i,hti,htf⟩

theorem fragment_correct {D : ℕ} (s a b d M H W : ℕ) (enc : Fin D → ℕ) (xs ys : List (Fin D)) (m : Mem)
    (hm : Safe W m) (hb : b < a+6 ∨ a+8 < b) (hd : d < a+6 ∨ a+8 < d)
    (hD : m.index d = D) (hbase : s+5 < m.index b) (hmap : MapAt a (m.index b) enc m)
    (hx : NamesAt a a (a+1) enc xs m) (hy : NamesAt a (a+2) (a+3) enc ys m)
    (hM : xs.length+ys.length ≤ M) (hh : M ≤ 2^H) (hw : 3+2*H ≤ W) :
    ∃ t, (fragment s a b d).Run (fun q : ℚ => ratBits q ≤ W) m (14*D+9*M+15) t ∧
      (∀ i : Fin D, t.data (m.index b+i.val) = (difference xs ys i : ℚ)) ∧
      t.data (s+3) = (top (List.ofFn (difference xs ys)) : ℚ) ∧ IndexFrame a m t ∧ DataFrame s (m.index b) D m t := by
  obtain ⟨t,k,hr,hk,hv,ht,hi,hf⟩ := block_correct s a b d M H W enc xs ys m
    hm hb hd hD hbase hmap hx hy hM hh hw
  exact ⟨t,(Fragment.Run.ofBlock hr).mono hk,hv,ht,hi,hf⟩

theorem orient_correct {D : ℕ} (s a b d H W : ℕ) (v : Fin D → ℤ) (ε : ℤ) (m : Mem)
    (hm : Safe W m) (hb : b < a+6 ∨ a+8 < b) (hd : d < a+6 ∨ a+8 < d)
    (hD : m.index d = D) (hbase : s+5 < m.index b) (he : ε = 1 ∨ ε = -1)
    (htag : m.data (s+5) = (ε : ℚ)) (hV : ∀ i : Fin D, m.data (m.index b+i.val) = (v i : ℚ))
    (hh : ∀ i, (v i).natAbs ≤ 2^H) (hw : 3+2*H ≤ W) :
    ∃ t, (orientFragment s a b d).Run (fun q : ℚ => ratBits q ≤ W) m (7*D+3) t ∧
      (∀ i : Fin D, t.data (m.index b+i.val) = ((ε*v i : ℤ) : ℚ)) ∧ IndexFrame a m t ∧
      (∀ i, i ≠ s → Outside (m.index b) D i → t.data i = m.data i) := by
  obtain ⟨t,k,hr,hk,hv,hi,hf⟩ := orient_eval_correct s a b d H W v ε m
    hm hb hd hD hbase he htag hV hh hw
  exact ⟨t,(Fragment.Run.ofBlock hr).mono hk,hv,hi,hf⟩

theorem fragment_fixedAccess (s a b d : ℕ) : (fragment s a b d).FixedAccess := by unfold fragment; infer_instance
theorem orient_fixedAccess (s a b d : ℕ) : (orientFragment s a b d).FixedAccess := by unfold orientFragment; infer_instance

end EF1FPO.V5ReplayNormalRAM
