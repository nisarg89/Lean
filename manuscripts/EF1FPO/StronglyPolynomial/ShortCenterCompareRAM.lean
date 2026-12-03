import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Sparse signed sums of rational center costs, independent of norm and sign products. -/
set_option autoImplicit false

namespace EF1FPO.V5ShortCenterCompareRAM

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) := ∀ j, ratBits (m.data j) ≤ W
abbrev IndexFrame (a : ℕ) (m t : Mem) := ∀ j, j < a+6 ∨ a+8 < j → t.index j = m.index j
abbrev DataFrame (u : ℕ) (m t : Mem) := ∀ j, j < u ∨ u+3 < j → t.data j = m.data j

/-- Slice entries are absolute factor addresses, as in the roster. -/
def NamesAt {D : ℕ} (a b l : ℕ) (enc : Fin D → ℕ) (xs : List (Fin D)) (m : Mem) : Prop :=
  m.index l = xs.length ∧ a+8 < m.index b ∧
    ∀ j (h : j < xs.length), m.index (m.index b+j) = enc xs[j]

/-- One extra immutable address hop follows the normal coefficient map to the center. -/
structure CenterMap {D : ℕ} (u a : ℕ) (enc : Fin D → ℕ) (q : Fin D → ℚ) (m : Mem) : Prop where
  names : ∀ i, a+8 < enc i
  hops : ∀ i, a+8 < m.index (enc i)
  outside : ∀ i, m.index (m.index (enc i)) < u ∨ u+3 < m.index (m.index (enc i))
  value : ∀ i, m.data (m.index (m.index (enc i))) = q i

def code (z : Ordering) : ℚ := match z with | .lt => -1 | .eq => 0 | .gt => 1

def term (positive : Bool) (x : ℚ) : ℚ := if positive then x else -x

def body (u a : ℕ) (positive : Bool) : Block := Block.straight
  [.addrLoad (a+8) (a+6), .addrLoad (a+8) (a+8), .addrLoad (a+8) (a+8),
    .load (u+1) (a+8), (if positive then .add u u (u+1) else .sub u u (u+1)), .incr (a+6) (a+6)]

def scan (u a b l : ℕ) (positive : Bool) : Block :=
  .seq (.op (.addrCopy (a+6) b)) (.forRange (a+7) l (body u a positive))

def dispatch (l r : ℕ) (lt eq gt : Block) : Block :=
  .branch (.scalarLT l r) lt (.branch (.scalarLT r l) gt eq)

def writeCode (u : ℕ) (z : Ordering) : Block := .op (.const (u+3) (code z))
def compareBlock (u : ℕ) : Block := dispatch (u+2) u (writeCode u .lt) (writeCode u .eq) (writeCode u .gt)

def block (u a : ℕ) : Block := .seq (Block.straight [.const u 0, .const (u+2) 0])
  (.seq (scan u a a (a+1) true) (.seq (scan u a (a+2) (a+3) false) (compareBlock u)))

def fragment (u a : ℕ) : Fragment := .ofBlock (block u a)


open Block.Eval
variable {D : ℕ}

theorem code_injective : Function.Injective code := by
  intro z w h
  cases z <;> cases w <;> first | rfl | norm_num [code] at h

private theorem put_safe {W : ℕ} {m : Mem} (h : Safe W m) (i : ℕ) {v : ℚ}
    (hv : ratBits v ≤ W) : Safe W (m.putData i v) := by
  intro j
  by_cases e : j = i
  · simpa [e] using hv
  · rw [Memory.putData_ne _ e]
    exact h j

theorem NamesAt.frame {a b l : ℕ} {enc : Fin D → ℕ} {xs : List (Fin D)} {m t : Mem}
    (h : NamesAt a b l enc xs m) (hb : b < a+6 ∨ a+8 < b) (hl : l < a+6 ∨ a+8 < l)
    (hf : IndexFrame a m t) : NamesAt a b l enc xs t := by
  refine ⟨(hf l hl).trans h.1, by rw [hf b hb]; exact h.2.1, ?_⟩
  intro j hj
  rw [hf b hb, hf _ (Or.inr (by have := h.2.1; omega))]
  exact h.2.2 j hj

theorem CenterMap.frame {u a : ℕ} {enc : Fin D → ℕ} {q : Fin D → ℚ} {m t : Mem}
    (h : CenterMap u a enc q m) (hi : IndexFrame a m t) (hd : DataFrame u m t) : CenterMap u a enc q t := by
  refine ⟨h.names, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hi _ (Or.inr (h.names i))]; exact h.hops i
  · rw [hi _ (Or.inr (h.names i)), hi _ (Or.inr (h.hops i))]; exact h.outside i
  · rw [hi _ (Or.inr (h.names i)), hi _ (Or.inr (h.hops i)), hd _ (h.outside i)]
    exact h.value i

private theorem term_height {Q : ℕ} {v : ℚ} (h : Height Q v) (pos : Bool) : Height Q (term pos v) := by
  cases pos
  · exact h.neg
  · exact h

set_option maxHeartbeats 1000000 in
theorem scan_correct (u a b l Q W K : ℕ) (enc : Fin D → ℕ) (q : Fin D → ℚ)
    (xs : List (Fin D)) (m : Mem) (pos : Bool) (hm : Safe W m)
    (_hb : b < a+6 ∨ a+8 < b) (hl : l < a+6 ∨ a+8 < l)
    (ht : NamesAt a b l enc xs m) (hc : CenterMap u a enc q m)
    (hq : ∀ i, Height Q (q i)) (hs : Height K (m.data u))
    (hw : 3+2*(K+(Q+1)*xs.length) ≤ W) :
    ∃ t, Block.Eval (Safe W) (scan u a b l pos) m (9*xs.length+3) t ∧
      t.data u = m.data u + (xs.map (term pos ∘ q)).sum ∧
      Height (K+(Q+1)*xs.length) (t.data u) ∧ IndexFrame a m t ∧
      (∀ i, i ≠ u → i ≠ u+1 → t.data i = m.data i) := by
  let I (j : ℕ) (x : Mem) := Safe W x ∧ x.index (a+7) = j ∧ x.index (a+6) = m.index b+j ∧
    IndexFrame a m x ∧ (∀ i, i ≠ u → i ≠ u+1 → x.data i = m.data i) ∧
    x.data u = m.data u + ((xs.take j).map (term pos ∘ q)).sum ∧ Height (K+(Q+1)*j) (x.data u)
  let z := m.putIndex (a+6) (m.index b)
  have hinit : I 0 (z.putIndex (a+7) 0) := by
    refine ⟨hm,by simp,by simp [z],?_,fun _ _ _ => rfl,by simp [z],by simpa [z] using hs⟩
    intro j hj
    simp only [z,Memory.putIndex_ne _ (show j ≠ a+7 by omega),Memory.putIndex_ne _ (show j ≠ a+6 by omega)]
  obtain ⟨t,rt,_,_,_,hif,hdf,hval,hH⟩ := forRange_invariant_exact
    (body := body u a pos) (a+7) l xs.length 6 I z hm hinit
    (fun _ x h => ⟨h.1,h.2.1,(h.2.2.2.1 l hl).trans ht.1⟩) (by
      intro j hj x ⟨sx,ix,px,xf,xd,xv,xH⟩
      let i := xs[j]
      let c := m.index (enc i)
      let d := m.index c
      have h₁ : x.index (x.index (a+6)) = enc i := by
        rw [px,xf _ (Or.inr (by have := ht.2.1; omega)),ht.2.2 j hj]
      let x₁ := x.putIndex (a+8) (enc i)
      have h₂ : x₁.index (x₁.index (a+8)) = c := by
        rw [show x₁.index (a+8) = enc i by simp [x₁]]
        rw [Memory.putIndex_ne _ (show enc i ≠ a+8 by have := hc.names i; omega)]
        exact xf _ (Or.inr (hc.names i))
      let x₂ := x₁.putIndex (a+8) c
      have h₃ : x₂.index (x₂.index (a+8)) = d := by
        rw [show x₂.index (a+8) = c by simp [x₂]]
        have hci : a+8 < c := hc.hops i
        simp only [x₂,x₁,Memory.putIndex_ne _ (show c ≠ a+8 by omega)]
        exact xf _ (Or.inr hci)
      let x₃ := x₂.putIndex (a+8) d
      have h₄ : x₃.data (x₃.index (a+8)) = q i := by
        have hd := hc.outside i
        have hdu : d ≠ u := by change d < u ∨ u+3 < d at hd; omega
        have hdv : d ≠ u+1 := by change d < u ∨ u+3 < d at hd; omega
        simpa only [x₃,x₂,x₁,Memory.putIndex_same,Memory.putIndex_data,xd d hdu hdv] using hc.value i
      let x₄ := x₃.putData (u+1) (q i)
      let x₅ := x₄.putData u (x.data u + term pos (q i))
      have hqbits : ratBits (q i) ≤ W := by
        rw [← hc.value i]; exact hm _
      have sx₄ : Safe W x₄ := put_safe sx _ hqbits
      have newH : Height (K+(Q+1)*(j+1)) (x.data u + term pos (q i)) := by
        have hh := xH.add (term_height (hq i) pos)
        rw [Nat.mul_succ]
        convert hh using 1
        omega
      have s₅ : Safe W x₅ := put_safe sx₄ _ (newH.ratBits.trans (le_trans
        (by have hb := Nat.mul_le_mul_left (Q+1) (show j+1 ≤ xs.length by omega); omega) hw))
      have e₁ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+6))) x 1 x₁ := by
        simpa only [h₁] using op_addrLoad x (a+8) (a+6) sx sx
      have e₂ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+8))) x₁ 1 x₂ := by
        simpa only [h₂] using op_addrLoad x₁ (a+8) (a+8) sx sx
      have e₃ : Block.Eval (Safe W) (.op (.addrLoad (a+8) (a+8))) x₂ 1 x₃ := by
        simpa only [h₃] using op_addrLoad x₂ (a+8) (a+8) sx sx
      have e₄ : Block.Eval (Safe W) (.op (.load (u+1) (a+8))) x₃ 1 x₄ := by
        simpa only [h₄] using op_load x₃ (u+1) (a+8) sx (by rw [h₄]; exact sx₄)
      have hu : x₄.data u = x.data u := by simp [x₄,x₃,x₂,x₁]
      have hv : x₄.data (u+1) = q i := by simp [x₄]
      have e₅ : Block.Eval (Safe W) (.op (if pos then .add u u (u+1) else .sub u u (u+1))) x₄ 1 x₅ := by
        cases pos
        · simpa [x₅,hu,hv,term,sub_eq_add_neg] using op_sub x₄ u u (u+1) sx₄ (by
            rw [hu,hv,sub_eq_add_neg]; exact s₅)
        · simpa [x₅,hu,hv,term] using op_add x₄ u u (u+1) sx₄ (by rw [hu,hv]; exact s₅)
      let out := x₅.putIndex (a+6) (x₅.index (a+6)+1)
      have e₆ := op_incr x₅ (a+6) (a+6) s₅ s₅
      refine ⟨out,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (.skip s₅)))))),
        s₅,by simp [out,x₅,x₄,x₃,x₂,x₁,ix],by simp [out,x₅,x₄,x₃,x₂,x₁,px,Nat.add_assoc],?_,?_,?_,?_⟩
      · intro k hk
        simpa only [out,x₅,x₄,x₃,x₂,x₁,
          Memory.putIndex_ne _ (show k ≠ a+6 by omega),Memory.putIndex_ne _ (show k ≠ a+7 by omega),
          Memory.putIndex_ne _ (show k ≠ a+8 by omega),Memory.putData_index] using xf k hk
      · intro k hku hkv
        simpa only [out,x₅,x₄,x₃,x₂,x₁,Memory.putIndex_data,Memory.putData_ne _ hku,
          Memory.putData_ne _ hkv] using xd k hku hkv
      · simp only [out,x₅,Memory.putIndex_data,Memory.putData_same]
        rw [xv,List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append]
        simp [i,Function.comp_def,add_assoc]
      · simpa [out,x₅] using newH)
  have copy := op_addrCopy m (a+6) b hm hm
  refine ⟨t, ?_, by simpa using hval, hH, hif, hdf⟩
  have hcost : 9*xs.length+3 = 1+(xs.length*(6+3)+2) := by omega
  rw [hcost]
  exact copy.seq rt

theorem dispatch_run {W l r k : ℕ} {m t : Mem} (f : Ordering → Block)
    (h : Block.Eval (Safe W) (f (compare (m.data l) (m.data r))) m k t) :
    ∃ j, j ≤ k+3 ∧ Block.Eval (Safe W) (dispatch l r (f .lt) (f .eq) (f .gt)) m j t := by
  rcases lt_trichotomy (m.data l) (m.data r) with hh | hh | hh
  · rw [compare_lt_iff_lt.mpr hh] at h
    exact ⟨1+k+1,by omega,.branchTrue (by simp [Cond.test,hh]) h⟩
  · rw [compare_eq_iff_eq.mpr hh] at h
    exact ⟨1+(1+k),by omega,.branchFalse (by simp [Cond.test,hh]) (.branchFalse (by simp [Cond.test,hh]) h)⟩
  · rw [compare_gt_iff_gt.mpr hh] at h
    exact ⟨1+(1+k+1),by omega,.branchFalse (by simp [Cond.test,hh.not_gt])
      (.branchTrue (by simp [Cond.test,hh]) h)⟩

private theorem code_bits (z : Ordering) : ratBits (code z) ≤ 3 := by cases z <;> decide

private theorem negative_sum (q : Fin D → ℚ) (ys : List (Fin D)) :
    (ys.map (term false ∘ q)).sum = - (ys.map q).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    rw [ih]
    simp [term,add_comm]

theorem center_correct (u a Q M W : ℕ) (enc : Fin D → ℕ) (q : Fin D → ℚ)
    (xs ys : List (Fin D)) (m : Mem) (hm : Safe W m)
    (hx : NamesAt a a (a+1) enc xs m) (hy : NamesAt a (a+2) (a+3) enc ys m)
    (hc : CenterMap u a enc q m) (hq : ∀ i, Height Q (q i))
    (hM : xs.length+ys.length ≤ M) (hw : 3+2*((Q+1)*M) ≤ W) :
    ∃ t k, k ≤ 9*M+12 ∧ Block.Eval (Safe W) (block u a) m k t ∧
      t.data (u+3) = code (compare 0 ((xs.map q).sum - (ys.map q).sum)) ∧
      IndexFrame a m t ∧ DataFrame u m t := by
  let x₁ := m.putData u 0
  let x₂ := x₁.putData (u+2) 0
  have h0 : ratBits (0 : ℚ) ≤ W := (code_bits .eq).trans (by omega)
  have s₁ : Safe W x₁ := put_safe hm _ h0
  have s₂ : Safe W x₂ := put_safe s₁ _ h0
  have e₀ : Block.Eval (Safe W) (Block.straight [.const u 0, .const (u+2) 0]) m 2 x₂ :=
    (op_const m u 0 hm s₁).seq ((op_const x₁ (u+2) 0 s₁ s₂).seq (.skip s₂))
  have hd₀ : DataFrame u m x₂ := by
    intro j hj
    simp only [x₂,x₁,Memory.putData_ne _ (show j ≠ u+2 by omega), Memory.putData_ne _ (show j ≠ u by omega)]
  have hi₀ : IndexFrame a m x₂ := fun _ _ => rfl
  have hval₀ : x₂.data u = 0 := by simp [x₂,x₁]
  have hzero : Height 0 (x₂.data u) := by simp [hval₀,Height]
  have hw₁ : 3+2*(0+(Q+1)*xs.length) ≤ W := by
    have h := Nat.mul_le_mul_left (Q+1) (show xs.length ≤ M by omega)
    omega
  obtain ⟨x,e₁,hxval,hxH,hxi,hxd⟩ := scan_correct u a a (a+1) Q W 0 enc q xs x₂ true s₂
    (Or.inl (by omega)) (Or.inl (by omega)) (hx.frame (Or.inl (by omega)) (Or.inl (by omega)) hi₀)
    (hc.frame hi₀ hd₀) hq hzero hw₁
  have hxi' : IndexFrame a m x := fun j hj => (hxi j hj).trans (hi₀ j hj)
  have hxd' : DataFrame u m x := fun j hj => (hxd j (by omega) (by omega)).trans (hd₀ j hj)
  have hw₂ : 3+2*((Q+1)*xs.length+(Q+1)*ys.length) ≤ W := by
    rw [← Nat.mul_add]
    have h := Nat.mul_le_mul_left (Q+1) hM
    omega
  obtain ⟨y,e₂,hyval,_,hyi,hyd⟩ := scan_correct u a (a+2) (a+3) Q W ((Q+1)*xs.length) enc q ys x false
    e₁.safe_end (Or.inl (by omega)) (Or.inl (by omega)) (hy.frame (Or.inl (by omega)) (Or.inl (by omega)) hxi')
    (hc.frame hxi' hxd') hq (by simpa using hxH) hw₂
  have hz : y.data (u+2) = 0 := by
    rw [hyd _ (by omega) (by omega), hxd _ (by omega) (by omega)]
    simp [x₂]
  have hsum : y.data u = (xs.map q).sum - (ys.map q).sum := by
    rw [hyval,hxval,hval₀,negative_sum]
    simp [term,Function.comp_def,sub_eq_add_neg]
  let z := compare (y.data (u+2)) (y.data u)
  let t := y.putData (u+3) (code z)
  have ht : Safe W t := put_safe e₂.safe_end _ ((code_bits z).trans (by omega))
  obtain ⟨k,hk,ec⟩ := dispatch_run (l := u+2) (r := u) (writeCode u)
    (op_const y (u+3) (code z) e₂.safe_end ht)
  have hmul := Nat.mul_le_mul_left 9 hM
  refine ⟨t,2+((9*xs.length+3)+((9*ys.length+3)+k)),by rw [Nat.mul_add] at hmul; omega,
    e₀.seq (e₁.seq (e₂.seq ec)),by simp [t,z,hz,hsum],
    fun j hj => (hyi j hj).trans (hxi' j hj),?_⟩
  intro j hj
  rw [show t.data j = y.data j from Memory.putData_ne _ (by omega) _,
    hyd j (by omega) (by omega),hxd' j hj]

instance (u a : ℕ) : (fragment u a).FixedAccess := by unfold fragment; infer_instance

end EF1FPO.V5ShortCenterCompareRAM
