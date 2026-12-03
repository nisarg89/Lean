import EF1FPO.StronglyPolynomial.RoundLeafUpdateRAM
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Native singleton seeds for the upper rounding roster. -/
set_option autoImplicit false

namespace EF1FPO.V5RoundSeedsRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5RoundLeafUpdateRAM (Layout RosterInput StartDataFrame)

private def flag (b : Bool) : ℚ := if b then 1 else 0
private abbrev markAddr (d : RoundData.Packed) (i g : ℕ) :=
  V5RoundPriceRAM.markAddr d.agents d.goods i g

/-- The exact agent-major support table produced by the price scan. -/
structure MarkInput (d : RoundData.Packed) (s : Memory ℚ) : Prop where
  base : s.index 13 = markAddr d 0 0
  cells : ∀ i < d.agents, ∀ g < d.goods, s.data (markAddr d i g) = flag (RoundData.marked d i g)

def IndexFrame (s t : Memory ℚ) : Prop :=
  ∀ j, j < 56 ∨ 68 ≤ j → t.index j = s.index j

private def ScanIndex (s t : Memory ℚ) : Prop :=
  ∀ j, j < 64 ∨ 68 ≤ j → t.index j = s.index j

private def ScanData (d : RoundData.Packed) (s t : Memory ℚ) : Prop :=
  ∀ j, (j = 0 ∨ 4 ≤ j) → (j < s.index 54 ∨ s.index 54+d.goods ≤ j) → t.data j = s.data j

private abbrev Safe (P : ℚ → Prop) (s : Memory ℚ) : Prop := ∀ j, P (s.data j)

private theorem putSafe {P : ℚ → Prop} {s : Memory ℚ} (hs : Safe P s) (a : ℕ)
    {x : ℚ} (hx : P x) : Safe P (s.putData a x) := by
  intro j
  by_cases h : j = a
  · subst j; simpa using hx
  · simpa [h] using hs j

private def seen (d : RoundData.Packed) (r g : ℕ) : List ℕ :=
  (List.range r).filter fun i => RoundData.marked d i g

/-- A transient cell is `n` for unseen, the ordinal for unique, and `-1` for multiple. -/
private def tally (n : ℕ) : List ℕ → ℚ
  | [] => n
  | [i] => i
  | _ :: _ :: _ => -1

private def tick (n i : ℕ) (x : ℚ) : ℚ :=
  if x < 0 then x else if x < (n : ℚ) then -1 else i

private def finish (n : ℕ) (x : ℚ) : ℚ := if x < 0 then n else x

private theorem seen_succ (d : RoundData.Packed) (r g : ℕ) :
    seen d (r+1) g = seen d r g ++ (if RoundData.marked d r g then [r] else []) := by
  cases h : RoundData.marked d r g <;> simp [seen,List.range_succ,List.filter_append,h]

private theorem tick_append (n i : ℕ) (xs : List ℕ) (hx : ∀ j ∈ xs, j < n) :
    tick n i (tally n xs) = tally n (xs ++ [i]) := by
  rcases xs with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · simp [tick,tally]
  · have ha : (a : ℚ) < (n : ℚ) := by exact_mod_cast hx a (by simp)
    simp [tick,tally,ha]
  · norm_num [tick,tally]

private theorem tally_next (d : RoundData.Packed) (r g : ℕ) (hr : r < d.agents) :
    (if RoundData.marked d r g then tick d.agents r (tally d.agents (seen d r g))
      else tally d.agents (seen d r g)) = tally d.agents (seen d (r+1) g) := by
  rw [seen_succ]
  cases RoundData.marked d r g
  · simp
  · simp only [↓reduceIte]
    exact tick_append _ _ _ (fun j hj => (List.mem_range.mp (List.mem_filter.mp hj).1).trans hr)

private theorem finish_tally (n : ℕ) (xs : List ℕ) :
    finish n (tally n xs) = ((if xs.length = 1 then xs.headD n else n) : ℚ) := by
  rcases xs with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · simp [finish,tally,not_lt_of_ge (show 0 ≤ (n : ℚ) by positivity)]
  · simp [finish,tally,not_lt_of_ge (show 0 ≤ (a : ℚ) by positivity)]
  · norm_num [finish,tally]

private theorem seen_bidders (d : RoundData.Packed) (g : ℕ) :
    seen d d.agents g = RoundKernel.bidders d (List.replicate d.agents true) g := by
  unfold seen RoundKernel.bidders
  apply List.filter_congr
  intro i hi
  have h : i < d.agents := List.mem_range.mp hi
  have read : PreparationMatrixWire.readCell false (List.replicate d.agents true) i = true := by
    rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
      List.getElem?_eq_getElem (by simpa using h)]
    simp
  simp [read]

private theorem seed_value (d : RoundData.Packed) (g : ℕ) (hg : g < d.goods) :
    finish d.agents (tally d.agents (seen d d.agents g)) =
      (RoundKernel.owner d (RoundKernel.start true d).2 g : ℚ) := by
  rw [finish_tally, seen_bidders, V5RoundLeafUpdateRAM.start_owner true d g hg]
  simp

private def markCase : Block := .seq (.op (.load 2 67))
  (.branch (.scalarLT 2 3) .skip
    (.branch (.scalarLT 2 0) (.straight [.const 2 (-1), .store 67 2]) (.op (.store 67 1))))
private def cell : Block := .seq (.op (.load 2 66)) (.branch (.scalarLT 3 2) markCase .skip)
private def cellStep : Block := .seq cell (.straight [.incr 66 66, .incr 67 67])
private def rowStep : Block := .seq (.op (.addrCopy 67 54))
  (.seq (.forRange 65 9 cellStep) (.straight [.const 2 1, .add 1 1 2]))
private def countBlock : Block := .seq (.straight [.const 1 0, .const 3 0, .addrCopy 66 13])
  (.forRange 64 8 rowStep)
private def finishCell : Block := .seq (.op (.load 2 67))
  (.branch (.scalarLT 2 3) (.op (.store 67 0)) .skip)
private def finishBlock : Block := .seq (.op (.addrCopy 67 54))
  (.forRange 65 9 (.seq finishCell (.op (.incr 67 67))))

private theorem markCase_run {P : ℚ → Prop} (n i : ℕ) (s : Memory ℚ) (hs : Safe P s)
    (h0 : s.data 0 = (n : ℚ)) (h1 : s.data 1 = (i : ℚ)) (h3 : s.data 3 = 0)
    (hp : 4 ≤ s.index 67) (hm : P (-1)) :
    ∃ t k, k ≤ 6 ∧ Block.Eval (Safe P) markCase s k t ∧ t.index = s.index ∧
      t.data (s.index 67) = tick n i (s.data (s.index 67)) ∧
      ∀ j, j ≠ 2 → j ≠ s.index 67 → t.data j = s.data j := by
  let x := s.data (s.index 67)
  let a := s.putData 2 x
  have ha := putSafe hs 2 (hs (s.index 67))
  have ea : Block.Eval (Safe P) (.op (.load 2 67)) s 1 a := op_load s 2 67 hs ha
  have Hneg : (Cond.scalarLT 2 3).test a = decide (x < 0) := by simp [Cond.test,a,h3]
  have Hnat : (Cond.scalarLT 2 0).test a = decide (x < (n : ℚ)) := by simp [Cond.test,a,h0]
  have hdst : s.index 67 ≠ 2 := by omega
  by_cases hneg : x < 0
  · have H : (Cond.scalarLT 2 3).test a = true := by simp [Hneg,hneg]
    refine ⟨a,3,by decide,ea.seq (.branchTrue H (.skip ha)),rfl,?_,?_⟩
    · simp [a,tick,x,hneg,hdst]
    · intro j hj _; simp [a,hj]
  · have H : (Cond.scalarLT 2 3).test a = false := by simp [Hneg,hneg]
    by_cases hnat : x < (n : ℚ)
    · have H' : (Cond.scalarLT 2 0).test a = true := by simp [Hnat,hnat]
      let b := a.putData 2 (-1)
      let t := b.putData (b.index 67) (b.data 2)
      have hb := putSafe ha 2 hm
      have et := (op_const a 2 (-1) ha hb).seq
        ((op_store b 67 2 hb (putSafe hb _ (hb 2))).seq (.skip (putSafe hb _ (hb 2))))
      refine ⟨t,6,le_rfl,ea.seq (.branchFalse H (.branchTrue H' et)),rfl,?_,?_⟩
      · simp [t,b,a,tick,x,hneg,hnat]
      · intro j hj hne; simp [t,b,a,hj,hne]
    · have H' : (Cond.scalarLT 2 0).test a = false := by simp [Hnat,hnat]
      let t := a.putData (a.index 67) (a.data 1)
      have et : Block.Eval (Safe P) (.op (.store 67 1)) a 1 t :=
        op_store a 67 1 ha (putSafe ha _ (ha 1))
      refine ⟨t,4,by decide,ea.seq (.branchFalse H (.branchFalse H' et)),rfl,?_,?_⟩
      · simp [t,a,tick,x,hneg,hnat,h1]
      · intro j hj hne; simp [t,a,hj,hne]

private theorem cell_run {P : ℚ → Prop} (n i : ℕ) (b : Bool) (s : Memory ℚ) (hs : Safe P s)
    (h0 : s.data 0 = (n : ℚ)) (h1 : s.data 1 = (i : ℚ)) (h3 : s.data 3 = 0)
    (hp : 4 ≤ s.index 67) (hb : s.data (s.index 66) = flag b) (hm : P (-1)) :
    ∃ t k, k ≤ 9 ∧ Block.Eval (Safe P) cell s k t ∧ t.index = s.index ∧
      t.data (s.index 67) = (if b then tick n i (s.data (s.index 67)) else s.data (s.index 67)) ∧
      ∀ j, j ≠ 2 → j ≠ s.index 67 → t.data j = s.data j := by
  let a := s.putData 2 (s.data (s.index 66))
  have ha := putSafe hs 2 (hs (s.index 66))
  have ea : Block.Eval (Safe P) (.op (.load 2 66)) s 1 a := op_load s 2 66 hs ha
  have hd : a.data (a.index 67) = s.data (s.index 67) := by simp [a,show s.index 67 ≠ 2 by omega]
  cases b
  · have H : (Cond.scalarLT 3 2).test a = false := by simp [a,Cond.test,hb,flag,h3]
    exact ⟨a,2,by decide,ea.seq (.branchFalse H (.skip ha)),rfl,hd,fun j hj _ => by simp [a,hj]⟩
  · have H : (Cond.scalarLT 3 2).test a = true := by simp [a,Cond.test,hb,flag,h3]
    obtain ⟨t,k,hk,et,ti,tv,tf⟩ := markCase_run n i a ha (by simp [a,h0]) (by simp [a,h1])
      (by simp [a,h3]) hp hm
    refine ⟨t,1+(1+k+1),by omega,ea.seq (.branchTrue H et),ti,?_,?_⟩
    · rw [hd] at tv
      exact tv
    · intro j hj hj'; exact (tf j hj hj').trans (by simp [a,hj])

private theorem mark_high (d : RoundData.Packed) (i g : ℕ) : 4 ≤ markAddr d i g := by
  unfold markAddr V5RoundPriceRAM.markAddr; omega

private theorem packet_end (d : RoundData.Packed) : 4 ≤ V5RoundLeafUpdateRAM.dataEnd d :=
  mark_high d d.agents 0

private theorem mark_lt (d : RoundData.Packed) {i g : ℕ} (hi : i < d.agents) (hg : g < d.goods) :
    markAddr d i g < V5RoundLeafUpdateRAM.dataEnd d := by
  have h := Nat.mul_le_mul_right d.goods (Nat.succ_le_of_lt hi)
  simp only [Nat.succ_mul] at h
  unfold V5RoundLeafUpdateRAM.dataEnd markAddr V5RoundPriceRAM.markAddr
  omega

private def TallyAt (d : RoundData.Packed) (base r c : ℕ) (t : Memory ℚ) : Prop :=
  ∀ g < d.goods, t.data (base+g) = tally d.agents (seen d (r + if g < c then 1 else 0) g)

def countCost (n m : ℕ) : ℕ := n*(14*m+8)+5

private theorem count_run {P : ℚ → Prop} (d : RoundData.Packed) (s : Memory ℚ)
    (hs : Safe P s) (hL : Layout d s) (hMarks : MarkInput d s)
    (hSent : s.data 0 = (d.agents : ℚ)) (hBlank : ∀ g < d.goods, s.data (s.index 54+g) = (d.agents : ℚ))
    (h0 : P 0) (h1 : P 1) (hm : P (-1)) (hNat : ∀ j ≤ d.agents, P (j : ℚ)) :
    ∃ t k, k ≤ countCost d.agents d.goods ∧ Block.Eval (Safe P) countBlock s k t ∧
      TallyAt d (s.index 54) d.agents 0 t ∧ ScanIndex s t ∧ ScanData d s t ∧ t.data 3 = 0 := by
  have high : 4 ≤ s.index 54 := (packet_end d).trans hL.owners
  let a := s.putData 1 0
  let b := a.putData 3 0
  let v := b.putIndex 66 (b.index 13)
  have ha := putSafe hs 1 h0
  have hb := putSafe ha 3 h0
  have pre : Block.Eval (Safe P) (.straight [.const 1 0, .const 3 0, .addrCopy 66 13]) s 3 v :=
    (op_const s 1 0 hs ha).seq ((op_const a 3 0 ha hb).seq ((op_addrCopy b 66 13 hb hb).seq (.skip hb)))
  let R (r : ℕ) (u : Memory ℚ) := Safe P u ∧ ScanIndex s u ∧ ScanData d s u ∧ u.data 3 = 0 ∧
    u.index 64 = r ∧ u.index 66 = markAddr d r 0 ∧ u.data 1 = (r : ℚ) ∧ TallyAt d (s.index 54) r 0 u
  have initR : R 0 (v.putIndex 64 0) := by
    refine ⟨hb,?_,?_,by simp [v,b],by simp,by simp [v,b,a,hMarks.base],by simp [v,b,a],?_⟩
    · intro j hj; simp [v,b,a,show j ≠ 64 by omega,show j ≠ 66 by omega]
    · intro j hj _; simp [v,b,a,show j ≠ 1 by omega,show j ≠ 3 by omega]
    · intro g hg
      have hg' := hBlank g hg
      simpa [v,b,a,seen,tally,show s.index 54+g ≠ 1 by omega,show s.index 54+g ≠ 3 by omega] using hg'
  have rStep : ∀ r < d.agents, ∀ u, R r u → ∃ t k, k ≤ 14*d.goods+5 ∧
      Block.Eval (Safe P) rowStep u k t ∧ R (r+1) (t.putIndex 64 (t.index 64+1)) := by
    intro r hr u ⟨hu,ui,ud,uz,ur,up,ul,ut⟩
    let w := u.putIndex 67 (u.index 54)
    let C (c : ℕ) (z : Memory ℚ) := Safe P z ∧ ScanIndex s z ∧ ScanData d s z ∧ z.data 3 = 0 ∧
      z.index 64 = r ∧ z.index 65 = c ∧ z.index 66 = markAddr d r c ∧ z.index 67 = s.index 54+c ∧
      z.data 1 = (r : ℚ) ∧ TallyAt d (s.index 54) r c z
    have initC : C 0 (w.putIndex 65 0) := by
      refine ⟨hu,?_,ud,uz,by simp [w,ur],by simp,by simp [w,up],by simp [w,ui 54 (by decide)],ul,ut⟩
      intro j hj; simp [w,show j ≠ 65 by omega,show j ≠ 67 by omega,ui j hj]
    have cStep : ∀ c < d.goods, ∀ z, C c z → ∃ t k, k ≤ 11 ∧
        Block.Eval (Safe P) cellStep z k t ∧ C (c+1) (t.putIndex 65 (t.index 65+1)) := by
      intro c hc z ⟨hz,zi,zd,zz,zr,zc,zm,zo,zl,zt⟩
      have hOld : z.data (z.index 67) = tally d.agents (seen d r c) := by
        rw [zo]; simpa using zt c hc
      have hMark : z.data (z.index 66) = flag (RoundData.marked d r c) := by
        rw [zm,zd _ (Or.inr (mark_high d r c)) (Or.inl ((mark_lt d hr hc).trans_le hL.owners))]
        exact hMarks.cells r hr c hc
      have sent : z.data 0 = (d.agents : ℚ) := (zd 0 (Or.inl rfl) (Or.inl (by omega))).trans hSent
      obtain ⟨e,k,hk,ev,ei,eVal,ed⟩ := cell_run d.agents r (RoundData.marked d r c) z hz sent zl zz
        (by rw [zo]; omega) hMark hm
      let e₁ := e.putIndex 66 (e.index 66+1)
      let e₂ := e₁.putIndex 67 (e₁.index 67+1)
      have he := ev.safe_end
      have adv : Block.Eval (Safe P) (.straight [.incr 66 66, .incr 67 67]) e 2 e₂ :=
        (op_incr e 66 66 he he).seq ((op_incr e₁ 67 67 he he).seq (.skip he))
      refine ⟨e₂,k+2,by omega,ev.seq adv,he,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro j hj; simp [e₂,e₁,ei,show j ≠ 65 by omega,show j ≠ 66 by omega,
          show j ≠ 67 by omega,zi j hj]
      · intro j hj ho
        exact (ed j (by omega) (by rw [zo]; omega)).trans (zd j hj ho)
      · exact (ed 3 (by decide) (by rw [zo]; omega)).trans zz
      · simp [e₂,e₁,ei,zr]
      · simp [e₂,e₁,ei,zc]
      · simp [e₂,e₁,ei,zm,markAddr,V5RoundPriceRAM.markAddr,Nat.add_assoc]
      · simp [e₂,e₁,ei,zo,Nat.add_assoc]
      · exact (ed 1 (by decide) (by rw [zo]; omega)).trans zl
      · intro g hg
        change e.data (s.index 54+g) = _
        by_cases eq : g = c
        · subst g
          have out := eVal.trans (congrArg (fun old => if RoundData.marked d r c then
            tick d.agents r old else old) hOld)
          rw [tally_next d r c hr,zo] at out
          simpa using out
        · rw [ed _ (by omega) (by rw [zo]; omega),zt g hg]
          have same : g < c+1 ↔ g < c := by omega
          simp only [same]
    obtain ⟨y,k,hk,ey,hy⟩ := forRange_invariant (safe := Safe P) 65 9 d.goods 11 C w hu initC
      (fun _ _ h => ⟨h.1,h.2.2.2.2.2.1,(h.2.1 9 (by decide)).trans hL.goods⟩) cStep
    rcases hy with ⟨hy,yi,yd,yz,yr,_,ym,_,yl,yt⟩
    let b := y.putData 2 1
    let t := b.putData 1 (b.data 1+b.data 2)
    have hb : Safe P b := putSafe hy 2 h1
    have castAdd : b.data 1+b.data 2 = ((r+1 : ℕ) : ℚ) := by simp [b,yl]
    have ht : Safe P t := putSafe hb 1 (castAdd.symm ▸ hNat (r+1) (by omega))
    have tail : Block.Eval (Safe P) (.straight [.const 2 1, .add 1 1 2]) y 2 t :=
      (op_const y 2 1 hy hb).seq ((op_add b 1 1 2 hb ht).seq (.skip ht))
    refine ⟨t,1+(k+2),by omega,(op_addrCopy u 67 54 hu hu).seq (ey.seq tail),
      ht,?_,?_,by simp [t,b,yz],by simp [t,b,yr],?_,by simp [t,castAdd],?_⟩
    · intro j hj; simp [t,b,show j ≠ 64 by omega,yi j hj]
    · intro j hj ho; simp [t,b,show j ≠ 1 by omega,show j ≠ 2 by omega,yd j hj ho]
    · simp [t,b,ym,markAddr,V5RoundPriceRAM.markAddr,Nat.add_mul,Nat.add_assoc]
    · intro g hg
      simpa [t,b,hg,show s.index 54+g ≠ 1 by omega,show s.index 54+g ≠ 2 by omega] using yt g hg
  obtain ⟨t,k,hk,run,ht⟩ := forRange_invariant (safe := Safe P) 64 8 d.agents (14*d.goods+5) R v hb initR
    (fun _ _ h => ⟨h.1,h.2.2.2.2.1,(h.2.1 8 (by decide)).trans hL.agents⟩) rStep
  have hbnd : 3+k ≤ countCost d.agents d.goods := by
    change k ≤ d.agents*(14*d.goods+5+3)+2 at hk
    unfold countCost
    rw [show 14*d.goods+5+3 = 14*d.goods+8 by omega] at hk
    omega
  exact ⟨t,3+k,hbnd,pre.seq run,ht.2.2.2.2.2.2.2,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩

private theorem finishCell_run {P : ℚ → Prop} (n : ℕ) (s : Memory ℚ) (hs : Safe P s)
    (h0 : s.data 0 = (n : ℚ)) (h3 : s.data 3 = 0) (hp : 4 ≤ s.index 67) :
    ∃ t k, k ≤ 4 ∧ Block.Eval (Safe P) finishCell s k t ∧ t.index = s.index ∧
      t.data (s.index 67) = finish n (s.data (s.index 67)) ∧
      ∀ j, j ≠ 2 → j ≠ s.index 67 → t.data j = s.data j := by
  let x := s.data (s.index 67)
  let a := s.putData 2 x
  have ha := putSafe hs 2 (hs (s.index 67))
  have ea : Block.Eval (Safe P) (.op (.load 2 67)) s 1 a := op_load s 2 67 hs ha
  have Hneg : (Cond.scalarLT 2 3).test a = decide (x < 0) := by simp [Cond.test,a,h3]
  by_cases hneg : x < 0
  · have H : (Cond.scalarLT 2 3).test a = true := by simp [Hneg,hneg]
    let t := a.putData (a.index 67) (a.data 0)
    refine ⟨t,4,le_rfl,ea.seq (.branchTrue H (op_store a 67 0 ha (putSafe ha _ (ha 0)))),rfl,?_,?_⟩
    · simp [t,a,finish,x,h0,hneg]
    · intro j hj hne; simp [t,a,hj,hne]
  · have H : (Cond.scalarLT 2 3).test a = false := by simp [Hneg,hneg]
    refine ⟨a,2,by decide,ea.seq (.branchFalse H (.skip ha)),rfl,?_,?_⟩
    · simp [a,finish,x,hneg,show s.index 67 ≠ 2 by omega]
    · intro j hj _; simp [a,hj]

def finishCost (m : ℕ) : ℕ := 8*m+3

/-- Exact upper seeds in the dense owner window, with no sentinel except `n`. -/
def Seeds (d : RoundData.Packed) (s : Memory ℚ) : Prop :=
  ∀ g < d.goods, s.data (s.index 54+g) = (RoundKernel.owner d (RoundKernel.start true d).2 g : ℚ)

private theorem finish_run {P : ℚ → Prop} (d : RoundData.Packed) (s : Memory ℚ)
    (hs : Safe P s) (hL : Layout d s) (hSent : s.data 0 = (d.agents : ℚ))
    (h3 : s.data 3 = 0) (hStart : TallyAt d (s.index 54) d.agents 0 s) :
    ∃ t k, k ≤ finishCost d.goods ∧ Block.Eval (Safe P) finishBlock s k t ∧
      Seeds d t ∧ ScanIndex s t ∧ ScanData d s t := by
  have high : 4 ≤ s.index 54 := (packet_end d).trans hL.owners
  let a := s.putIndex 67 (s.index 54)
  let Inv (c : ℕ) (z : Memory ℚ) := Safe P z ∧ ScanIndex s z ∧ ScanData d s z ∧ z.data 3 = 0 ∧
    z.index 65 = c ∧ z.index 67 = s.index 54+c ∧ ∀ g < d.goods,
      z.data (s.index 54+g) = if g < c then finish d.agents (s.data (s.index 54+g)) else s.data (s.index 54+g)
  have init : Inv 0 (a.putIndex 65 0) := by
    refine ⟨hs,?_,fun _ _ _ => rfl,h3,by simp,by simp [a],?_⟩
    · intro j hj; simp [a,show j ≠ 65 by omega,show j ≠ 67 by omega]
    · intro g _; simp [a]
  have step : ∀ c < d.goods, ∀ z, Inv c z → ∃ t k, k ≤ 5 ∧
      Block.Eval (Safe P) (.seq finishCell (.op (.incr 67 67))) z k t ∧
      Inv (c+1) (t.putIndex 65 (t.index 65+1)) := by
    intro c hc z ⟨hz,zi,zd,zz,zc,zo,zt⟩
    have sent : z.data 0 = (d.agents : ℚ) := (zd 0 (Or.inl rfl) (Or.inl (by omega))).trans hSent
    obtain ⟨e,k,hk,ev,ei,eVal,ed⟩ := finishCell_run d.agents z hz sent zz (by rw [zo]; omega)
    let t := e.putIndex 67 (e.index 67+1)
    have he := ev.safe_end
    refine ⟨t,k+1,by omega,ev.seq (op_incr e 67 67 he he),he,?_,?_,?_,?_,?_,?_⟩
    · intro j hj; simp [t,ei,show j ≠ 65 by omega,show j ≠ 67 by omega,zi j hj]
    · intro j hj ho; exact (ed j (by omega) (by rw [zo]; omega)).trans (zd j hj ho)
    · exact (ed 3 (by decide) (by rw [zo]; omega)).trans zz
    · simp [t,ei,zc]
    · simp [t,ei,zo,Nat.add_assoc]
    · intro g hg
      change e.data (s.index 54+g) = _
      by_cases eq : g = c
      · subst g
        rw [zo] at eVal
        simpa [zt c hc] using eVal
      · rw [ed _ (by omega) (by rw [zo]; omega),zt g hg]
        have same : g < c+1 ↔ g < c := by omega
        simp only [same]
  obtain ⟨t,k,hk,run,ht⟩ := forRange_invariant (safe := Safe P) 65 9 d.goods 5 Inv a hs init
    (fun _ _ h => ⟨h.1,h.2.2.2.2.1,(h.2.1 9 (by decide)).trans hL.goods⟩) step
  rcases ht with ⟨_,ti,td,_,_,_,ts⟩
  refine ⟨t,1+k,by unfold finishCost; omega,(op_addrCopy s 67 54 hs hs).seq run,?_,ti,td⟩
  intro g hg
  simp only [ti 54 (by decide),ts g hg,hg,↓reduceIte]
  have h := hStart g hg
  simp only [Nat.not_lt_zero,↓reduceIte,Nat.add_zero] at h
  rw [h,seed_value d g hg]

private theorem layout_of_frame {d : RoundData.Packed} {s t : Memory ℚ}
    (h : Layout d s) (f : IndexFrame s t) : Layout d t := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [f 8 (by decide),f 9 (by decide),f 12 (by decide),f 52 (by decide),f 54 (by decide)]
  · exact h.agents
  · exact h.goods
  · exact h.prices
  · exact h.active
  · exact h.owners
  · exact h.separate

private theorem idx_trans {s t u : Memory ℚ} (f : IndexFrame s t) (g : IndexFrame t u) : IndexFrame s u :=
  fun j hj => (g j hj).trans (f j hj)

private theorem data_trans {d : RoundData.Packed} {s t u : Memory ℚ} (f : IndexFrame s t)
    (h : StartDataFrame d s t) (g : StartDataFrame d t u) : StartDataFrame d s u := by
  intro j hj ha ho
  exact (g j hj (by rwa [f 52 (by decide)]) (by rwa [f 54 (by decide)])).trans (h j hj ha ho)

private theorem initIndex {s t : Memory ℚ} (f : V5RoundLeafUpdateRAM.IndexFrame s t) : IndexFrame s t :=
  fun j hj => f j (by omega)

private theorem scanIndex {s t : Memory ℚ} (f : ScanIndex s t) : IndexFrame s t :=
  fun j hj => f j (by omega)

private theorem MarkInput.transport {d : RoundData.Packed} {s t : Memory ℚ} (h : MarkInput d s)
    (hL : Layout d s) (hi : IndexFrame s t) (hd : StartDataFrame d s t) : MarkInput d t := by
  refine ⟨(hi 13 (by decide)).trans h.base,?_⟩
  intro i hi' g hg
  have lt := mark_lt d hi' hg
  rw [hd _ (mark_high d i g) (Or.inl (lt.trans_le hL.active)) (Or.inl (lt.trans_le hL.owners))]
  exact h.cells i hi' g hg

/-- Relate the price fragment's validated readback to the singleton scan, without copying marks. -/
theorem marks_of_packet (d : RoundData.Packet) (s : Memory ℚ)
    (hb : V5RoundPriceRAM.Banks d.inst.n d.inst.m s)
    (h : ∀ (i : d.inst.Agent) (g : d.inst.Good),
      s.data (V5RoundPriceRAM.markAddr d.inst.n d.inst.m i.val g.val) =
        if RoundData.marked d.pack i.val g.val then 1 else 0) : MarkInput d.pack s := by
  refine ⟨hb.2.2.2.2.2,?_⟩
  intro i hi g hg
  exact h ⟨i,hi⟩ ⟨g,hg⟩

/-- Clears the current owner slots, scans the exact marks, and normalizes multiple bidders. -/
def seedFragment : Fragment := .seq (V5RoundLeafUpdateRAM.initFragment false)
  (.seq (.ofBlock countBlock) (.ofBlock finishBlock))

/-- Full upper initialization, without preloaded singleton owners. -/
def fragment : Fragment := .seq seedFragment (V5RoundLeafUpdateRAM.initFragment true)

def seedCost (n m : ℕ) : ℕ := V5RoundLeafUpdateRAM.initCost n m + (countCost n m + finishCost m)

def cost (n m : ℕ) : ℕ := seedCost n m + V5RoundLeafUpdateRAM.initCost n m

theorem cost_formula (n m : ℕ) : cost n m = 14*n*m+26*n+18*m+30 := by
  unfold cost seedCost countCost finishCost V5RoundLeafUpdateRAM.initCost
  ring

theorem cost_bound (n m : ℕ) : cost n m ≤ 30*(n+1)*(m+1) := by
  have h : 30*(n+1)*(m+1) = cost n m + (16*n*m+4*n+12*m) := by rw [cost_formula]; ring
  omega

/-- A reusable quadratic clock when both prepared dimensions fit the caller's size. -/
theorem cost_polyBound {n m x : ℕ} (hn : n ≤ x) (hm : m ≤ x) :
    cost n m ≤ RAM.polyBound 30 2 x := by
  apply (cost_bound n m).trans
  rw [RAM.polyBound,pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn)) (Nat.succ_le_succ hm)

instance : fragment.FixedAccess := by
  unfold fragment seedFragment V5RoundLeafUpdateRAM.initFragment
  infer_instance

/-- Certify all seed cells and a frame, starting with arbitrary old roster contents. -/
theorem run_seeds (d : RoundData.Packed) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (s.data j)) (hL : Layout d s) (hM : MarkInput d s)
    (h0 : P 0) (h1 : P 1) (hm : P (-1)) (hNat : ∀ j ≤ d.agents, P (j : ℚ)) :
    ∃ t, seedFragment.Run P s (seedCost d.agents d.goods) t ∧ Seeds d t ∧ IndexFrame s t ∧
      StartDataFrame d s t := by
  obtain ⟨u,ru,hu,ui,us,uf⟩ := V5RoundLeafUpdateRAM.run_start_framed false d s P hs hL h1 hNat
    (fun h => by cases h)
  have ui' := initIndex ui
  have hLu := layout_of_frame hL ui'
  have blank : ∀ g < d.goods, u.data (u.index 54+g) = (d.agents : ℚ) := by
    intro g hg
    simpa [V5RoundLeafUpdateRAM.start_owner false d g hg] using hu.2 g hg
  obtain ⟨v,kv,hkv,ev,vT,vi,vd,vz⟩ := count_run d u ru.safe_end hLu (hM.transport hL ui' uf)
    us blank h0 h1 hm hNat
  have vi' := scanIndex vi
  have hLv := layout_of_frame hLu vi'
  have vSent : v.data 0 = (d.agents : ℚ) :=
    (vd 0 (Or.inl rfl) (Or.inl (by have := (packet_end d).trans hLu.owners; omega))).trans us
  have vT' : TallyAt d (v.index 54) d.agents 0 v := by rwa [vi' 54 (by decide)]
  obtain ⟨t,kt,hkt,et,tSeeds,ti,td⟩ := finish_run d v ev.safe_end hLv vSent vz vT'
  have ti' := scanIndex ti
  refine ⟨t,ru.seq (((Fragment.Run.ofBlock ev).mono hkv).seq ((Fragment.Run.ofBlock et).mono hkt)),
    tSeeds,idx_trans (idx_trans ui' vi') ti',?_⟩
  exact data_trans ui' uf (data_trans vi' (fun j hj _ ho => vd j (.inr hj) ho)
    (fun j hj _ ho => td j (.inr hj) ho))

/-- Run native singleton seeding then the existing framed upper initializer. -/
theorem run_upper (d : RoundData.Packed) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ j, P (s.data j)) (hL : Layout d s) (hM : MarkInput d s)
    (h0 : P 0) (h1 : P 1) (hm : P (-1)) (hNat : ∀ j ≤ d.agents, P (j : ℚ)) :
    ∃ t, fragment.Run P s (cost d.agents d.goods) t ∧ RosterInput d (RoundKernel.start true d) t ∧
      IndexFrame s t ∧ t.data 0 = (d.agents : ℚ) ∧ StartDataFrame d s t := by
  obtain ⟨u,ru,hSeeds,ui,uf⟩ := run_seeds d s P hs hL hM h0 h1 hm hNat
  obtain ⟨t,rt,hr,ti,ts,tf⟩ := V5RoundLeafUpdateRAM.run_start_framed true d u P ru.safe_end
    (layout_of_frame hL ui) h1 hNat (fun _ => hSeeds)
  exact ⟨t,ru.seq rt,hr,idx_trans ui (initIndex ti),ts,data_trans ui uf tf⟩

/-- The ambient width is unchanged: only integers in `[-1,n]` are generated. -/
theorem run_upper_bits (d : RoundData.Packed) (s : Memory ℚ) (W : ℕ)
    (hs : ∀ j, ratBits (s.data j) ≤ W) (hn : ratBits (d.agents : ℚ) ≤ W)
    (hL : Layout d s) (hM : MarkInput d s) :
    ∃ t, fragment.Run (fun q : ℚ => ratBits q ≤ W) s (cost d.agents d.goods) t ∧
      RosterInput d (RoundKernel.start true d) t ∧ IndexFrame s t ∧
      t.data 0 = (d.agents : ℚ) ∧ StartDataFrame d s t := by
  have hW : 3 ≤ W := by unfold ratBits at hn; omega
  refine run_upper d s (fun q => ratBits q ≤ W) hs hL hM
    ((show ratBits (0 : ℚ) = 3 by decide).le.trans hW)
    ((show ratBits (1 : ℚ) = 3 by decide).le.trans hW)
    ((show ratBits (-1 : ℚ) = 3 by decide).le.trans hW) ?_
  intro j hj
  apply le_trans _ hn
  have hl : j.log2 ≤ d.agents.log2 := by
    by_cases hz : j = 0
    · simp [hz]
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hz).2 (hj.trans_lt Nat.lt_log2_self))
  simpa only [ratBits,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast] using
    Nat.add_le_add_right (Nat.add_le_add_left hl 3) (Nat.log2 1)

end EF1FPO.V5RoundSeedsRAM
