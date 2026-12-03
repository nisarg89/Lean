import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize
namespace EF1FPO.V5SignProductRAM
abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) := ∀ j, ratBits (m.data j) ≤ W

def Sparse (s a base len : ℕ) (xs : List ℚ) (m : Mem) : Prop :=
  m.index len = xs.length ∧ a+8 < m.index base ∧
    ∀ j (h : j < xs.length),
      s+5 < m.index (m.index base+j) ∧ m.data (m.index (m.index base+j)) = xs[j]

def productBody (s a dst : ℕ) : Block := Block.straight
  [.addrLoad (a+8) (a+6), .load (s+2) (a+8), .mul dst dst (s+2), .incr (a+6) (a+6)]

def product (s a dst base len : ℕ) : Block := .seq (.op (.const dst 1))
  (.seq (.op (.addrCopy (a+6) base)) (.forRange (a+7) len (productBody s a dst)))

def compareBlock (l r : ℕ) (lt eq gt : Block) : Block :=
  .branch (.scalarLT l r) lt (.branch (.scalarLT r l) gt eq)

def code (z : Ordering) : ℚ := match z with | .lt => -1 | .eq => 0 | .gt => 1

def signOf (neg pos w : ℚ) : Ordering := match compare neg pos with
  | .eq => compare 0 w
  | z => z

def emit (s : ℕ) (z : Ordering) : Block := .op (.const (s+5) (code z))
def emitSign (s : ℕ) : Block := compareBlock (s+1) s (emit s .lt)
  (compareBlock (s+4) (s+3) (emit s .lt) (emit s .eq) (emit s .gt)) (emit s .gt)

def block (s a : ℕ) : Block := .seq (product s a s a (a+1))
  (.seq (product s a (s+1) (a+2) (a+3)) (.seq (.op (.const (s+4) 0)) (emitSign s)))
def fragment (s a : ℕ) : Fragment := .ofBlock (block s a)

open Block.Eval

private theorem put_safe {W : ℕ} {m : Mem} (h : Safe W m) (i : ℕ) {v : ℚ} (hv : ratBits v ≤ W) :
    Safe W (m.putData i v) := by
  intro j
  by_cases hji : j=i
  · simpa [hji] using hv
  · rw [Memory.putData_ne _ hji]
    exact h j

set_option maxHeartbeats 650000 in
theorem product_correct (s a dst base len H W : ℕ) (xs : List ℚ) (m : Mem)
    (hDst : dst = s ∨ dst = s+1) (hbase : base < a+6) (hlen : len < a+6)
    (hm : Safe W m) (hp : Sparse s a base len xs m) (hh : ∀ q ∈ xs, Height H q)
    (hw : 3+2*(H*xs.length) ≤ W) :
    ∃ t, Block.Eval (Safe W) (product s a dst base len) m (7*xs.length+4) t ∧
      t.data dst = xs.prod ∧ (∀ i, i ≠ dst → i ≠ s+2 → t.data i = m.data i) ∧
      (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) := by
  obtain ⟨hlen',hbase',hr⟩ := hp
  have hne : dst ≠ s+2 := by omega
  let u := m.putData dst 1
  let v := u.putIndex (a+6) (m.index base)
  have hu : Safe W u := put_safe hm _ ((show ratBits (1 : ℚ) ≤ 3 by decide).trans (by omega))
  have hv : Safe W v := hu
  let I (j : ℕ) (t : Mem) := Safe W t ∧ t.index (a+7) = j ∧ t.index (a+6) = m.index base+j ∧
    (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) ∧
    (∀ i, i ≠ dst → i ≠ s+2 → t.data i = m.data i) ∧
    t.data dst = (xs.take j).prod ∧ Height (H*j) (t.data dst)
  have hi : I 0 (v.putIndex (a+7) 0) := by
    refine ⟨hv, by simp, by simp [v], ?_, ?_, by simp [v,u], by simp [v,u,Height]⟩
    · intro i h
      simp only [v,Memory.putIndex_ne _ (show i ≠ a+7 by omega), Memory.putIndex_ne _ (show i ≠ a+6 by omega),
        Memory.putData_index, u]
    · intro i h₁ _
      simp only [v,u,Memory.putIndex_data,Memory.putData_ne _ h₁]
  obtain ⟨t,rt,_,_,_,hif,hdf,hval,_⟩ := forRange_invariant_exact (body := productBody s a dst)
    (a+7) len xs.length 4 I v hv hi (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.1 _ (Or.inl hlen)).trans hlen'⟩) (by
      intro j hj x ⟨sx,ix,px,xf,xd,xv,xh⟩
      obtain ⟨hn,hhv⟩ := hr j hj
      let adr := m.index (m.index base+j)
      have hadr : x.index (x.index (a+6)) = adr := by
        rw [px, xf _ (Or.inr (by omega))]
      let x₁ := x.putIndex (a+8) adr
      have x₁safe : Safe W x₁ := sx
      have r₁ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+6))) x 1 x₁ := by
        have h := op_addrLoad (safe := Safe W) x (a+8) (a+6) sx sx
        simpa only [hadr] using h
      have hf : x₁.data (x₁.index (a+8)) = xs[j] := by
        have hx : x.data adr = m.data adr := xd adr (by dsimp [adr]; omega) (by dsimp [adr]; omega)
        simp only [x₁,Memory.putIndex_same,Memory.putIndex_data]
        exact hx.trans hhv
      let x₂ := x₁.putData (s+2) xs[j]
      have hxs := hh xs[j] (List.getElem_mem hj)
      have hfactor : ratBits (xs[j]) ≤ W := by
        rw [← hhv]
        exact hm _
      have x₂safe : Safe W x₂ := put_safe x₁safe _ hfactor
      have r₂ : Block.Eval (Safe W) (.op (.load (s+2) (a+8))) x₁ 1 x₂ := by
        have h := op_load x₁ (s+2) (a+8) x₁safe (by rw [hf]; exact x₂safe)
        simpa only [hf] using h
      let x₃ := x₂.putData dst (x.data dst*xs[j])
      have xp : Height (H*(j+1)) (x.data dst*xs[j]) := by
        rw [Nat.mul_succ]
        exact xh.mul hxs
      have x₃safe : Safe W x₃ := put_safe x₂safe _ (xp.ratBits.trans
        (le_trans (by have h := Nat.mul_le_mul_left H (show j+1 ≤ xs.length by omega); omega) hw))
      have hmul : x₂.data dst * x₂.data (s+2) = x.data dst*xs[j] := by simp [x₂,x₁,hne]
      have r₃ : Block.Eval (Safe W) (.op (.mul dst dst (s+2))) x₂ 1 x₃ := by
        have h := op_mul x₂ dst dst (s+2) x₂safe (by rw [hmul]; exact x₃safe)
        simpa only [hmul] using h
      let out := x₃.putIndex (a+6) (x₃.index (a+6)+1)
      have r₄ := op_incr (safe := Safe W) x₃ (a+6) (a+6) x₃safe (show Safe W out from x₃safe)
      refine ⟨out, r₁.seq (r₂.seq (r₃.seq (r₄.seq (.skip (show Safe W out from x₃safe))))),
        x₃safe, by simp [out,x₃,x₂,x₁,ix], by simp [out,x₃,x₂,x₁,px,Nat.add_assoc], ?_, ?_, ?_, ?_⟩
      · intro i h
        simp only [out,x₃,x₂,x₁,Memory.putIndex_ne _ (show i ≠ a+7 by omega),
          Memory.putIndex_ne _ (show i ≠ a+6 by omega),Memory.putIndex_ne _ (show i ≠ a+8 by omega),
          Memory.putData_index,xf i h]
      · intro i h₁ h₂
        simp only [out,x₃,x₂,x₁,Memory.putIndex_data,Memory.putData_ne _ h₁,Memory.putData_ne _ h₂,xd i h₁ h₂]
      · simp only [out,x₃,Memory.putIndex_data,Memory.putData_same]
        rw [xv,List.take_succ_eq_append_getElem hj,List.prod_append]
        simp
      · simpa [out,x₃] using xp)
  have rc := op_const m dst 1 hm hu
  have rp : Block.Eval (Safe W) (.op (.addrCopy (a+6) base)) u 1 v := op_addrCopy u (a+6) base hu hv
  have hc : 7*xs.length+4 = 1+(1+(xs.length*(4+3)+2)) := by omega
  refine ⟨t, ?_, by simpa using hval, hdf,hif⟩
  rw [hc]
  exact rc.seq (rp.seq rt)

private theorem compare_eval {W l r k : ℕ} {m t : Mem} (f : Ordering → Block)
    (h : Block.Eval (Safe W) (f (compare (m.data l) (m.data r))) m k t) :
    ∃ n ≤ k+3, Block.Eval (Safe W) (compareBlock l r (f .lt) (f .eq) (f .gt)) m n t := by
  rcases lt_trichotomy (m.data l) (m.data r) with hl | he | hg
  · rw [compare_lt_iff_lt.mpr hl] at h
    exact ⟨1+k+1, by omega, .branchTrue (by simp [Cond.test,hl]) h⟩
  · rw [compare_eq_iff_eq.mpr he] at h
    have hl : (Cond.scalarLT l r).test m = false := by simp [Cond.test,he]
    have hr : (Cond.scalarLT r l).test m = false := by simp [Cond.test,he]
    exact ⟨1+(1+k),by omega,.branchFalse hl (.branchFalse hr h)⟩
  · rw [compare_gt_iff_gt.mpr hg] at h
    have hl : (Cond.scalarLT l r).test m = false := by simp [Cond.test,hg.not_gt]
    have hr : (Cond.scalarLT r l).test m = true := by simp [Cond.test,hg]
    exact ⟨1+(1+k+1),by omega,.branchFalse hl (.branchTrue hr h)⟩

private theorem emit_run (s W : ℕ) (m : Mem) (z : Ordering) (hm : Safe W m) (hw : 3 ≤ W) :
    Block.Eval (Safe W) (emit s z) m 1 (m.putData (s+5) (code z)) := by
  have h : ratBits (code z) ≤ 3 := by cases z <;> decide
  exact op_const m (s+5) (code z) hm (put_safe hm _ (h.trans hw))

private theorem emitSign_correct (s W : ℕ) (m : Mem) (hm : Safe W m) (hw : 3 ≤ W)
    (hz : m.data (s+4) = 0) :
    ∃ k ≤ 7, Block.Eval (Safe W) (emitSign s) m k
      (m.putData (s+5) (code (signOf (m.data (s+1)) (m.data s) (m.data (s+3))))) := by
  let f : Ordering → Block := fun z => match z with
    | .lt => emit s .lt
    | .eq => compareBlock (s+4) (s+3) (emit s .lt) (emit s .eq) (emit s .gt)
    | .gt => emit s .gt
  let out := m.putData (s+5) (code (signOf (m.data (s+1)) (m.data s) (m.data (s+3))))
  have hb : ∃ k ≤ 4, Block.Eval (Safe W) (f (compare (m.data (s+1)) (m.data s))) m k out := by
    cases h : compare (m.data (s+1)) (m.data s) with
    | lt => exact ⟨1, by decide, by simpa [f,out,signOf,h] using emit_run s W m .lt hm hw⟩
    | gt => exact ⟨1, by decide, by simpa [f,out,signOf,h] using emit_run s W m .gt hm hw⟩
    | eq =>
      have hinner := emit_run s W m (compare (m.data (s+4)) (m.data (s+3))) hm hw
      obtain ⟨k,hk,hr⟩ := compare_eval (l:=s+4) (r:=s+3) (emit s) hinner
      exact ⟨k, hk, by simpa [f,out,signOf,h,hz] using hr⟩
  obtain ⟨k,hk,hr⟩ := hb
  obtain ⟨l,hl,he⟩ := compare_eval (l:=s+1) (r:=s) f hr
  exact ⟨l,by omega,he⟩

private theorem sparse_frame {s a base len : ℕ} {xs : List ℚ} {m t : Mem}
    (h : Sparse s a base len xs m) (hb : base < a+6) (hl : len < a+6)
    (hd : ∀ i, s+5 < i → t.data i = m.data i)
    (hi : ∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) : Sparse s a base len xs t := by
  obtain ⟨hl',hb',h⟩ := h
  refine ⟨(hi _ (Or.inl hl)).trans hl', ?_, ?_⟩
  · rw [hi _ (Or.inl hb)]; exact hb'
  · intro j hj
    rw [hi _ (Or.inl hb),hi _ (Or.inr (by omega))]
    exact ⟨(h j hj).1,(hd _ (h j hj).1).trans (h j hj).2⟩

theorem block_correct (s a H M W : ℕ) (xs ys : List ℚ) (m : Mem)
    (hm : Safe W m) (hx : Sparse s a a (a+1) xs m) (hy : Sparse s a (a+2) (a+3) ys m)
    (hh : ∀ q ∈ xs ++ ys, Height H q) (hM : xs.length+ys.length ≤ M) (hw : 3+2*(H*M) ≤ W) :
    ∃ t k, Block.Eval (Safe W) (block s a) m k t ∧ k ≤ 7*M+16 ∧
      t.data (s+5) = code (signOf ys.prod xs.prod (m.data (s+3))) ∧
      (∀ i, i < s ∨ i = s+3 ∨ s+5 < i → t.data i = m.data i) ∧
      (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) := by
  have pay (n : ℕ) (hn : n ≤ M) : 3+2*(H*n) ≤ W := by
    have h := Nat.mul_le_mul_left H hn
    omega
  obtain ⟨u,ru,hpos,huf,hui⟩ := product_correct s a s a (a+1) H W xs m (Or.inl rfl)
    (by omega) (by omega) hm hx (fun x h => hh x (List.mem_append_left _ h)) (pay _ (by omega))
  have hy' : Sparse s a (a+2) (a+3) ys u := sparse_frame hy (by omega) (by omega)
    (fun i hi => huf i (by omega) (by omega)) hui
  obtain ⟨v,rv,hneg,hvf,hvi⟩ := product_correct s a (s+1) (a+2) (a+3) H W ys u (Or.inr rfl)
    (by omega) (by omega) ru.safe_end hy' (fun x h => hh x (List.mem_append_right _ h)) (pay _ (by omega))
  let z := v.putData (s+4) 0
  have h0 : Safe W z := put_safe rv.safe_end _ ((show ratBits (0 : ℚ) ≤ 3 by decide).trans (by omega))
  have r0 := op_const v (s+4) 0 rv.safe_end h0
  obtain ⟨k,hk,rk⟩ := emitSign_correct s W z h0 (by omega) (by simp [z])
  let t := z.putData (s+5) (code (signOf (z.data (s+1)) (z.data s) (z.data (s+3))))
  have rn : Block.Eval (Safe W) (block s a) m
      ((7*xs.length+4)+((7*ys.length+4)+(1+k))) t := ru.seq (rv.seq (r0.seq rk))
  have hP : z.data s = xs.prod := by
    rw [show z.data s = v.data s from Memory.putData_ne _ (by omega) _, hvf _ (by omega) (by omega),hpos]
  have hN : z.data (s+1) = ys.prod := by
    rw [show z.data (s+1) = v.data (s+1) from Memory.putData_ne _ (by omega) _,hneg]
  have hT : z.data (s+3) = m.data (s+3) := by
    rw [show z.data (s+3) = v.data (s+3) from Memory.putData_ne _ (by omega) _,
      hvf _ (by omega) (by omega), huf _ (by omega) (by omega)]
  refine ⟨t, _, rn, by omega, by simp [t,hP,hN,hT], ?_, ?_⟩
  · intro i hi
    simp only [t,z,Memory.putData_ne _ (show i ≠ s+5 by omega),Memory.putData_ne _ (show i ≠ s+4 by omega),
      hvf i (by omega) (by omega),huf i (by omega) (by omega)]
  · intro i hi
    exact (hvi i hi).trans (hui i hi)

theorem fragment_correct (s a H M W : ℕ) (xs ys : List ℚ) (m : Mem)
    (hm : Safe W m) (hx : Sparse s a a (a+1) xs m) (hy : Sparse s a (a+2) (a+3) ys m)
    (hh : ∀ q ∈ xs ++ ys, Height H q) (hM : xs.length+ys.length ≤ M) (hw : 3+2*(H*M) ≤ W) :
    ∃ t, (fragment s a).Run (fun x : ℚ => ratBits x ≤ W) m (7*M+16) t ∧
      t.data (s+5) = code (signOf ys.prod xs.prod (m.data (s+3))) ∧
      (∀ i, i < s ∨ i = s+3 ∨ s+5 < i → t.data i = m.data i) ∧
      (∀ i, i < a+6 ∨ a+8 < i → t.index i = m.index i) := by
  obtain ⟨t,k,hr,hk,ho,hdf,hif⟩ := block_correct s a H M W xs ys m hm hx hy hh hM hw
  exact ⟨t,(Fragment.Run.ofBlock hr).mono hk,ho,hdf,hif⟩

theorem fragment_fixedAccess (s a : ℕ) : (fragment s a).FixedAccess := by
  unfold fragment
  infer_instance

end EF1FPO.V5SignProductRAM
