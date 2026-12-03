import EF1FPO.StronglyPolynomial.RivalLevelsRAMSpec

/-! Charged native short-cost rival scans and composition into the cutoff row. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5RivalLevelsRAM
open OAI.Optimization.LinearProgramming.RAM Block
open Prod.Lex

private abbrev E (P : ℚ → Prop) := Block.Eval (Memory.AllData P)
private def Steps (P : ℚ → Prop) (b : Block) (m : Mem) (c : ℕ) (t : Mem) : Prop :=
  ∃ k ≤ c, E P b m k t

private theorem Steps.seq {P : ℚ → Prop} {a b : Block} {m t u : Mem} {i j : ℕ}
    (ha : Steps P a m i t) (hb : Steps P b t j u) : Steps P (.seq a b) m (i+j) u := by
  obtain ⟨k,hk,er⟩ := ha
  obtain ⟨l,hl,es⟩ := hb
  exact ⟨k+l, Nat.add_le_add hk hl, er.seq es⟩

private theorem Steps.mono {P : ℚ → Prop} {b : Block} {m t : Mem} {i j : ℕ}
    (h : Steps P b m i t) (hij : i ≤ j) : Steps P b m j t := by
  obtain ⟨k,hk,er⟩ := h
  exact ⟨k,hk.trans hij,er⟩

private theorem Steps.safe {P : ℚ → Prop} {b : Block} {m t : Mem} {i : ℕ}
    (h : Steps P b m i t) : t.AllData P := by
  obtain ⟨_,_,er⟩ := h
  exact er.safe_end

private theorem exactSteps {P : ℚ → Prop} {b : Block} {m t : Mem} {i : ℕ}
    (h : E P b m i t) : Steps P b m i t := ⟨i, le_rfl, h⟩

@[simp] private theorem data_index (m : Mem) (j x r : ℕ) : (m.putIndex j x).data r = m.data r := rfl
@[simp] private theorem index_data (m : Mem) (j r : ℕ) (x : ℚ) : (m.putData j x).index r = m.index r := rfl
@[simp] private theorem putData_self (m : Mem) (j : ℕ) (x : ℚ) : (m.putData j x).data j = x := by
  simp [Memory.putData]
@[simp] private theorem putIndex_self (m : Mem) (j x : ℕ) : (m.putIndex j x).index j = x := by
  simp [Memory.putIndex]
private theorem putData_ne (m : Mem) {j r : ℕ} (h : r ≠ j) (x : ℚ) :
    (m.putData j x).data r = m.data r := Function.update_of_ne h _ _
private theorem putIndex_ne (m : Mem) {j r : ℕ} (h : r ≠ j) (x : ℕ) :
    (m.putIndex j x).index r = m.index r := Function.update_of_ne h _ _

private theorem copy_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (d r : ℕ) :
    E P (.op (.copy d r)) m 1 (m.putData d (m.data r)) :=
  Eval.op_copy m d r hs (hs.putData d (hs r))
private theorem load_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (d r : ℕ) :
    E P (.op (.load d r)) m 1 (m.putData d (m.data (m.index r))) :=
  Eval.op_load m d r hs (hs.putData d (hs _))
private theorem const_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (d : ℕ) (x : ℚ) (hx : P x) :
    E P (.op (.const d x)) m 1 (m.putData d x) := Eval.op_const m d x hs (hs.putData d hx)
private theorem addr_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (d r : ℕ) :
    E P (.op (.addrCopy d r)) m 1 (m.putIndex d (m.index r)) := Eval.op_addrCopy m d r hs hs
private theorem indirect_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (d r : ℕ) :
    E P (.op (.addrLoad d r)) m 1 (m.putIndex d (m.index (m.index r))) := Eval.op_addrLoad m d r hs hs
private theorem store_op {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (a r : ℕ) :
    E P (.op (.store a r)) m 1 (m.putData (m.index a) (m.data r)) :=
  Eval.op_store m a r hs (hs.putData _ (hs r))

private theorem advance_eval {P : ℚ → Prop} (m : Mem) (safe : m.AllData P) (p n : ℕ) :
    E P (skipN p n) m n (m.putIndex p (m.index p+n)) := by
  induction n generalizing m with
  | zero => simpa [skipN, Block.straight, Memory.putIndex] using Eval.skip safe
  | succ n ih =>
    let u := m.putIndex p (m.index p+1)
    have h := (Eval.op_incr m p p safe (show u.AllData P from safe)).seq (ih u safe)
    simpa [skipN, List.replicate_succ, Block.straight, u, Memory.putIndex,
      Function.update_idem, Nat.add_assoc, Nat.add_comm 1 n, Nat.one_add] using h

private theorem branch_eval {P : ℚ → Prop} {m t : Mem} {a b : Block} {k : ℕ} (x y : ℕ)
    (h : Steps P (if m.data x < m.data y then a else b) m k t) :
    Steps P (.branch (.scalarLT x y) a b) m (k+2) t := by
  by_cases hx : m.data x < m.data y
  · rw [ite_eq_left hx] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l+1,by omega,Eval.branchTrue (by simp [Cond.test,hx]) r⟩
  · rw [ite_eq_right hx] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l,by omega,Eval.branchFalse (by simp [Cond.test,hx]) r⟩

private theorem lex_eval {P : ℚ → Prop} {m t : Mem} {a b : Block} {k : ℕ} (x p y q : ℕ)
    (h : Steps P (if V5CutoffRAM.ReadKey m x p < V5CutoffRAM.ReadKey m y q then a else b) m k t) :
    Steps P (V5CutoffRAM.lexBranch x p y q a b) m (k+4) t := by
  unfold V5CutoffRAM.lexBranch
  by_cases hxy : m.data x < m.data y
  · have hh : V5CutoffRAM.ReadKey m x p < V5CutoffRAM.ReadKey m y q :=
      Prod.Lex.toLex_lt_toLex.mpr (.inl hxy)
    rw [ite_eq_left hh] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l+1,by omega,Eval.branchTrue (by simp [Cond.test,hxy]) r⟩
  · by_cases hyx : m.data y < m.data x
    · have hh : ¬ V5CutoffRAM.ReadKey m x p < V5CutoffRAM.ReadKey m y q :=
        not_lt_of_ge (Prod.Lex.toLex_lt_toLex.mpr (.inl hyx)).le
      rw [ite_eq_right hh] at h
      obtain ⟨l,hl,r⟩ := h
      exact ⟨1+(1+l+1),by omega,Eval.branchFalse (by simp [Cond.test,hxy])
        (Eval.branchTrue (by simp [Cond.test,hyx]) r)⟩
    · have he : m.data x = m.data y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      have hh : V5CutoffRAM.ReadKey m x p < V5CutoffRAM.ReadKey m y q ↔ m.data p < m.data q := by
        simp [V5CutoffRAM.ReadKey, Prod.Lex.toLex_lt_toLex, he]
      rw [if_congr hh rfl rfl] at h
      obtain ⟨l,hl,r⟩ := branch_eval p q h
      exact ⟨1+(1+l),by omega,Eval.branchFalse (by simp [Cond.test,hxy])
        (Eval.branchFalse (by simp [Cond.test,hyx]) r)⟩

private theorem kept_ne {r i : ℕ} (hr : V5CutoffRAM.Kept r) (hi : i % 2 = 0 ∧ i < 26) : r ≠ i := by
  unfold V5CutoffRAM.Kept at hr
  rintro rfl
  omega

private theorem small_protected (m : Mem) (layout : Layout m) {r : ℕ} (hr : V5CutoffRAM.Kept r)
    (hs : r < 64) : Protected m r :=
  ⟨hr, fun g hg eq => by have := layout.values g hg; omega,
    fun g hg eq => by have := layout.marks g hg; omega⟩

private theorem frame_trans {m a b : Mem} (h : Frame m a)
    (hd : ∀ q, Protected m q → b.data q = a.data q)
    (hi : ∀ q, V5CutoffRAM.Kept q → b.index q = a.index q) : Frame m b :=
  ⟨fun q hq => (hd q hq).trans (h.1 q hq), fun q hq => (hi q hq).trans (h.2 q hq)⟩

private def DataKeep (a : ℕ) : Prop := a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 4 ∧ a ≠ 6 ∧ a ≠ 8 ∧ a ≠ 10
private def IndexKeep (a : ℕ) : Prop := a ≠ 2 ∧ a ≠ 4 ∧ a ≠ 12
private def Quiet (m t : Mem) : Prop :=
  (∀ a, DataKeep a → t.data a = m.data a) ∧ (∀ a, IndexKeep a → t.index a = m.index a)

private theorem data_keep {a : ℕ} (h : V5CutoffRAM.Kept a) : DataKeep a := by
  unfold V5CutoffRAM.Kept at h; unfold DataKeep; omega
private theorem index_keep {a : ℕ} (h : V5CutoffRAM.Kept a) : IndexKeep a := by
  unfold V5CutoffRAM.Kept at h; unfold IndexKeep; omega
private theorem quiet_refl (m : Mem) : Quiet m m := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
private theorem quiet_trans {a b c : Mem} (h : Quiet a b) (g : Quiet b c) : Quiet a c :=
  ⟨fun j hj => (g.1 j hj).trans (h.1 j hj), fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

private def flagLoad (t : Mem) : Mem :=
  (t.putIndex 12 (t.index 4+2)).putData 8 (t.data (t.index 4+2))

private theorem flag_eval {P : ℚ → Prop} {t : Mem} (hs : t.AllData P) :
    E P (.seq (.op (.addrCopy 12 4)) (.seq (skipN 12 2) (.op (.load 8 12)))) t 4 (flagLoad t) := by
  have r₁ := addr_op hs 12 4
  have r₂ := advance_eval _ r₁.safe_end 12 2
  have r₃ := load_op r₂.safe_end 8 12
  simpa [flagLoad, Memory.putIndex, Memory.putData, Function.update_idem] using r₁.seq (r₂.seq r₃)

private theorem max_eval {P : ℚ → Prop} {u : Mem} (hs : u.AllData P) :
    ∃ v, Steps P (V5CutoffRAM.lexBranch 0 2 4 10 (V5CutoffRAM.copyKey 0 2 4 10) .skip) u 6 v ∧
      V5CutoffRAM.ReadKey v 0 2 = max (V5CutoffRAM.ReadKey u 0 2) (V5CutoffRAM.ReadKey u 4 10) ∧
      (∀ a, a ≠ 0 → a ≠ 2 → v.data a = u.data a) ∧ v.index = u.index := by
  by_cases h : V5CutoffRAM.ReadKey u 0 2 < V5CutoffRAM.ReadKey u 4 10
  · let v := (u.putData 0 (u.data 4)).putData 2 (u.data 10)
    have r₁ := copy_op hs 0 4
    have r₂ := copy_op r₁.safe_end 2 10
    have run : E P (V5CutoffRAM.copyKey 0 2 4 10) u 2 v := by
      simpa [v, V5CutoffRAM.copyKey, Block.straight, Memory.putData] using
        r₁.seq (r₂.seq (Eval.skip r₂.safe_end))
    have hi : Steps P (if V5CutoffRAM.ReadKey u 0 2 < V5CutoffRAM.ReadKey u 4 10 then
        V5CutoffRAM.copyKey 0 2 4 10 else .skip) u 2 v := by rw [ite_eq_left h]; exact exactSteps run
    exact ⟨v, lex_eval 0 2 4 10 hi, by rw [max_eq_right h.le]; simp [V5CutoffRAM.ReadKey, v, Memory.putData],
      by intro a h0 h2; simp [v, Memory.putData,h0,h2], rfl⟩
  · have hi : Steps P (if V5CutoffRAM.ReadKey u 0 2 < V5CutoffRAM.ReadKey u 4 10 then
        V5CutoffRAM.copyKey 0 2 4 10 else .skip) u 2 u := by
      rw [ite_eq_right h]; exact (exactSteps (Eval.skip hs)).mono (by decide)
    exact ⟨u, lex_eval 0 2 4 10 hi, (max_eq_left (le_of_not_gt h)).symm, fun _ _ _ => rfl, rfl⟩

private theorem leaf_eval {P : ℚ → Prop} {m t : Mem} (marked : Bool) (layout : Layout m)
    (safe : Safe P m) (frame : Frame m t) {i : ℕ} (hi : i < m.index 50 * m.index 62)
    (hp : t.index 4 = entry m i) (active : flag m i) (hs : t.AllData P)
    (hmark : marked = false → t.data 10 = 0) :
    ∃ u, Steps P (rivalLoad marked) t 10 u ∧
      (∀ a, a ≠ 4 → a ≠ 6 → a ≠ 10 → u.data a = t.data a) ∧
      (∀ a, a ≠ 12 → u.index a = t.index a) ∧
      V5CutoffRAM.ReadKey u 4 10 = leaf marked m i ∧ (marked = false → u.data 10 = 0) := by
  have hp0 := (layout.records i hi).1
  have hp4 := (layout.records i hi).2.2
  let a := t.putIndex 12 (t.index (t.index 4))
  let b := a.putData 4 (a.data (a.index 12))
  let c := b.putData 6 (b.data (b.index 4))
  let d := c.putData 4 (c.data 4 + c.data 6)
  have r₁ := indirect_op hs 12 4
  have r₂ := load_op r₁.safe_end 4 12
  have r₃ := load_op r₂.safe_end 6 4
  have htarget : t.index (entry m i) = m.index (entry m i) := frame.2 _ hp0.1
  have hvalue : c.data 4 + c.data 6 = leafValue m i := by
    have hco := frame.1 _ (layout.coordinates i hi active)
    have hco' := frame.1 _ hp0
    have ht := kept_ne hp0.1 (by decide : 4 % 2 = 0 ∧ 4 < 26)
    simp [c,b,a,leafValue,putData_ne,putIndex_ne,hp,htarget,hco,hco',ht]
  have hP : P (c.data 4 + c.data 6) := by rw [hvalue]; exact safe.leaf _ hi active
  have r₄ := Eval.op_add c 4 4 6 r₃.safe_end (r₃.safe_end.putData 4 hP)
  have main : E P (.straight [.addrLoad 12 4, .load 4 12, .load 6 4, .add 4 4 6]) t 4 d := by
    simpa [Block.straight] using r₁.seq (r₂.seq (r₃.seq (r₄.seq (Eval.skip r₄.safe_end))))
  have valueD : d.data 4 = leafValue m i := by dsimp only [d]; rw [putData_self,hvalue]
  have markD : d.data 10 = t.data 10 := by simp [d,c,b,a,Memory.putData,Memory.putIndex]
  cases marked with
  | false =>
    exact ⟨d, (exactSteps (main.seq (Eval.skip main.safe_end))).mono (by decide),
      by intro j h4 h6 h10; simp [d,c,b,a,putData_ne,h4,h6],
      by intro j hn; simp [d,c,b,a,putIndex_ne,hn],
      by simp [V5CutoffRAM.ReadKey, leaf,valueD,markD,hmark rfl], fun _ => markD.trans (hmark rfl)⟩
  | true =>
    let v := d.putIndex 12 (d.index 4)
    let w := v.putIndex 12 (v.index 12+4)
    let z := w.putData 10 (w.data (w.index 12))
    have r₅ := addr_op main.safe_end 12 4
    have r₆ := advance_eval v r₅.safe_end 12 4
    have r₇ := load_op r₆.safe_end 10 12
    have checked : E P (rivalLoad true) t 10 z := main.seq (r₅.seq (r₆.seq r₇))
    have hleaf : z.data 10 = m.data (entry m i+4) := by
      have h4 := kept_ne hp4.1 (by decide : 4 % 2 = 0 ∧ 4 < 26)
      have h6 := kept_ne hp4.1 (by decide : 6 % 2 = 0 ∧ 6 < 26)
      have ptr : w.index 12 = entry m i+4 := by simp [w,v,d,c,b,a,Memory.putIndex,hp]
      rw [show z.data 10 = w.data (w.index 12) by exact putData_self _ _ _, ptr]
      change d.data (entry m i+4) = _
      dsimp only [d, c, b]
      rw [putData_ne c h4, putData_ne b h6, putData_ne a h4]
      exact frame.1 _ hp4
    exact ⟨z, exactSteps checked,
      by intro j h4 h6 h10; simp [z,w,v,d,c,b,a,putData_ne,h4,h6,h10],
      by intro j hn; simp [z,w,v,d,c,b,a,putIndex_ne,hn],
      by
        have hv : z.data 4 = leafValue m i := by
          rw [show z.data 4 = w.data 4 from putData_ne _ (by decide : 4 ≠ 10) _]
          exact valueD
        simp [V5CutoffRAM.ReadKey,leaf,hleaf,hv], by simp⟩

private theorem rival_eval {P : ℚ → Prop} {m t : Mem} (marked : Bool) (layout : Layout m)
    (safe : Safe P m) (frame : Frame m t) {i : ℕ} (hi : i < m.index 50 * m.index 62)
    (hp : t.index 4 = entry m i) (hz : t.data 12 = 0) (hs : t.AllData P)
    (hmark : marked = false → t.data 10 = 0) :
    ∃ u, Steps P (rivalStep marked) t 28 u ∧ Quiet t u ∧
      u.index 4 = t.index 4 + 6 ∧ u.index 2 = t.index 2 ∧
      V5CutoffRAM.ReadKey u 0 2 = (if flag m i then
        max (V5CutoffRAM.ReadKey t 0 2) (leaf marked m i) else V5CutoffRAM.ReadKey t 0 2) ∧
      (marked = false → u.data 10 = 0) := by
  let f := flagLoad t
  have rf := flag_eval hs
  have df (j : ℕ) (h : j ≠ 8) : f.data j = t.data j := by simp [f,flagLoad,putData_ne,h]
  have ix (j : ℕ) (h : j ≠ 12) : f.index j = t.index j := by simp [f,flagLoad,putIndex_ne,h]
  have ff : Quiet t f := ⟨fun j hj => df j hj.2.2.2.2.1, fun j hj => ix j hj.2.2⟩
  have hf : f.data 12 < f.data 8 ↔ flag m i := by
    simp [f,flagLoad,flag,hp,df 12 (by decide),hz,frame.1 _ (layout.records i hi).2.1,Memory.putData]
  have fk : V5CutoffRAM.ReadKey f 0 2 = V5CutoffRAM.ReadKey t 0 2 := by
    simp [V5CutoffRAM.ReadKey, df 0 (by decide), df 2 (by decide)]
  let update := V5CutoffRAM.lexBranch 0 2 4 10 (V5CutoffRAM.copyKey 0 2 4 10) .skip
  have b : ∃ z, Steps P (.branch (.scalarLT 12 8) (.seq (rivalLoad marked) update) .skip) f 18 z ∧
      Quiet f z ∧ z.index 4 = f.index 4 ∧ z.index 2 = f.index 2 ∧
      V5CutoffRAM.ReadKey z 0 2 = (if flag m i then
        max (V5CutoffRAM.ReadKey t 0 2) (leaf marked m i) else V5CutoffRAM.ReadKey t 0 2) ∧
      (marked = false → z.data 10 = 0) := by
    by_cases h : flag m i
    · have fr := frame_trans frame (fun j hj => ff.1 j (data_keep hj.1)) (fun j hj => ff.2 j (index_keep hj))
      obtain ⟨u, rl, d, e, k, hμ⟩ := leaf_eval marked layout safe fr hi ((ix 4 (by decide)).trans hp) h
        rf.safe_end (fun hn => (df 10 (by decide)).trans (hmark hn))
      obtain ⟨z, ru, hk, hd, he⟩ := max_eval rl.safe
      have bstep : Steps P (if f.data 12 < f.data 8 then .seq (rivalLoad marked) update else .skip)
          f 16 z := by rw [ite_eq_left (hf.mpr h)]; exact rl.seq ru
      refine ⟨z, branch_eval 12 8 bstep, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
      · intro j hj
        exact (hd j hj.1 hj.2.1).trans (d j hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.2)
      · intro j hj; rw [he, e j hj.2.2]
      · rw [he, e 4 (by decide)]
      · rw [he, e 2 (by decide)]
      · have eq : V5CutoffRAM.ReadKey u 0 2 = V5CutoffRAM.ReadKey f 0 2 := by
          simp [V5CutoffRAM.ReadKey, d 0 (by decide) (by decide) (by decide),
            d 2 (by decide) (by decide) (by decide)]
        rw [hk,eq,k,fk,ite_eq_left h]
      · intro hn; exact (hd 10 (by decide) (by decide)).trans (hμ hn)
    · have bstep : Steps P (if f.data 12 < f.data 8 then .seq (rivalLoad marked) update else .skip)
          f 16 f := by
        rw [ite_eq_right (fun hh => h (hf.mp hh))]
        exact (exactSteps (Eval.skip rf.safe_end)).mono (by decide)
      exact ⟨f, branch_eval 12 8 bstep, quiet_refl f, rfl, rfl, by simp [h,fk],
        fun hn => (df 10 (by decide)).trans (hmark hn)⟩
  obtain ⟨z, rb, qb, p4,p2,hkey,hm⟩ := b
  let u := z.putIndex 4 (z.index 4+6)
  have rlast := advance_eval z rb.safe 4 6
  have run := (exactSteps rf).seq (rb.seq (exactSteps rlast))
  have quiet : Quiet t u := quiet_trans ff (quiet_trans qb
    ⟨fun _ _ => rfl, fun j hj => putIndex_ne _ hj.2.1 _⟩)
  exact ⟨u, run, quiet, by simp [u,p4,ix 4 (by decide)],
    by simp [u,putIndex_ne (r := 2) (j := 4),p2,ix 2 (by decide)], hkey, hm⟩

private theorem record_index {m : Mem} {g j : ℕ} (hg : g < m.index 50) (hj : j < m.index 62) :
    g * m.index 62+j < m.index 50 * m.index 62 := by
  calc
    _ < (g+1)*m.index 62 := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hg)

private theorem one_good_eval {P : ℚ → Prop} {m t : Mem} (marked : Bool) (layout : Layout m)
    (safe : Safe P m) (frame : Frame m t) {g : ℕ} (hg : g < m.index 50)
    (hs : t.AllData P) (h12 : t.data 12 = 0) (hmark : marked = false → t.data 10 = 0)
    (h4 : t.index 4 = entry m (g*m.index 62)) :
    ∃ v, Steps P (.seq (.straight [.copy 0 60, .const 2 0])
        (.forRange 2 62 (rivalStep marked))) t (4 + (m.index 62)*31) v ∧
      Quiet t v ∧ v.index 4 = entry m ((g+1)*m.index 62) ∧
      V5CutoffRAM.ReadKey v 0 2 = bestPrefix marked m g (m.index 62) ∧
      (marked = false → v.data 10 = 0) := by
  let a := t.putData 0 (t.data 60)
  let w := a.putData 2 0
  have ra := copy_op hs 0 60
  have rw' := const_op ra.safe_end 2 0 safe.zero
  have start : E P (.straight [.copy 0 60, .const 2 0]) t 2 w := by
    simpa [Block.straight,a,w] using ra.seq (rw'.seq (Eval.skip rw'.safe_end))
  let I (j : ℕ) (v : Mem) := v.AllData P ∧ Quiet t v ∧ v.index 2 = j ∧
    v.index 4 = entry m (g*m.index 62+j) ∧
    V5CutoffRAM.ReadKey v 0 2 = bestPrefix marked m g j ∧ (marked = false → v.data 10 = 0)
  have h60 := frame.1 60 (small_protected m layout (Or.inr (by decide : 26 ≤ 60)) (by decide))
  have init : I 0 (w.putIndex 2 0) := by
    refine ⟨start.safe_end, ⟨?_,?_⟩, rfl, ?_, ?_, ?_⟩
    · intro j hj; simp [w,a,putData_ne,hj.1,hj.2.1]
    · intro j hj; simp [w,a,putIndex_ne,hj.1]
    · simp [w,a,putIndex_ne (r := 4) (j := 2),h4]
    · simp [V5CutoffRAM.ReadKey,w,a,putData_ne (r := 0) (j := 2),floor,h60,bestPrefix]
    · intro hn; simpa [w,a,Memory.putData] using hmark hn
  have shape : ∀ j v, I j v → v.AllData P ∧ v.index 2 = j ∧ v.index 62 = m.index 62 := by
    intro j v hv
    exact ⟨hv.1,hv.2.2.1,(hv.2.1.2 62 (by simp [IndexKeep])).trans (frame.2 62 (Or.inr (by decide)))⟩
  have body : ∀ j < m.index 62, ∀ v, I j v → ∃ z k, k ≤ 28 ∧ E P (rivalStep marked) v k z ∧
      I (j+1) (z.putIndex 2 (z.index 2+1)) := by
    intro j hj v hv
    obtain ⟨hv,q,idx,p,k,hμ⟩ := hv
    have vf := frame_trans frame (fun r hr => q.1 r (data_keep hr.1)) (fun r hr => q.2 r (index_keep hr))
    have vz : v.data 12 = 0 := (q.1 12 (by simp [DataKeep])).trans h12
    obtain ⟨z, ⟨c,hc,run⟩, qz, h₄,h₂,kz,hm⟩ := rival_eval marked layout safe vf
      (record_index hg hj) p vz hv hμ
    refine ⟨z,c,hc,run, run.safe_end, ⟨?_,?_⟩, ?_, ?_, ?_, hm⟩
    · exact (quiet_trans q qz).1
    · intro r hr; rw [putIndex_ne _ hr.1]; exact (quiet_trans q qz).2 r hr
    · simp [h₂,idx]
    · rw [putIndex_ne _ (by decide : (4:ℕ) ≠ 2), h₄, p, entry, entry, Nat.mul_add]
      omega
    · change V5CutoffRAM.ReadKey z 0 2 = _
      simpa only [bestPrefix,k] using kz
  obtain ⟨v,k,hk,r,hv⟩ := Eval.forRange_invariant 2 62 (m.index 62) 28 I w start.safe_end init shape body
  obtain ⟨_,q,_,p,key,hm⟩ := hv
  refine ⟨v, ((exactSteps start).seq ⟨k,hk,r⟩).mono (by omega), q, ?_, key, hm⟩
  rw [p, Nat.add_mul, Nat.one_mul]

private theorem assoc_eval {P : ℚ → Prop} {a b c : Block} {m t : Mem} {k : ℕ}
    (h : E P (.seq (.seq a b) c) m k t) : E P (.seq a (.seq b c)) m k t := by
  cases h with
  | seq first last =>
    cases first with
    | seq fa fb => simpa only [Nat.add_assoc] using fa.seq (fb.seq last)
private theorem store_eval {P : ℚ → Prop} {t : Mem} (hs : t.AllData P)
    (hx : t.index 14 ≠ 2) (hxy : t.index 14 ≠ t.index 16) :
    ∃ u, E P (.seq (.straight [.store 14 0, .store 16 2]) (.seq (skipN 14 2) (skipN 16 2))) t 6 u ∧
      u.data (t.index 14) = t.data 0 ∧ u.data (t.index 16) = t.data 2 ∧
      (∀ q, q ≠ t.index 14 → q ≠ t.index 16 → u.data q = t.data q) ∧
      u.index 14 = t.index 14+2 ∧ u.index 16 = t.index 16+2 ∧
      (∀ q, q ≠ 14 → q ≠ 16 → u.index q = t.index q) := by
  let a := t.putData (t.index 14) (t.data 0)
  let b := a.putData (t.index 16) (t.data 2)
  let c := b.putIndex 14 (b.index 14+2)
  let u := c.putIndex 16 (c.index 16+2)
  have ra := store_op hs 14 0
  have rb := store_op ra.safe_end 16 2
  have rh : E P (.straight [.store 14 0, .store 16 2]) t 2 b := by
    simpa [Block.straight,a,b,putData_ne,hx.symm] using ra.seq (rb.seq (Eval.skip rb.safe_end))
  have rc := advance_eval b rh.safe_end 14 2
  have ru := advance_eval c rc.safe_end 16 2
  refine ⟨u,rh.seq (rc.seq ru),?_,?_,?_,?_,?_,?_⟩
  · simp [u,c,b,a,putData_ne,hxy]
  · simp [u,c,b,a]
  · intro q hq hq'; simp [u,c,b,a,putData_ne,hq,hq']
  · simp [u,c,b,a,Memory.putIndex]
  · simp [u,c,b,a,Memory.putIndex]
  · intro q hq hq'; simp [u,c,b,a,putIndex_ne,hq,hq']

private def GoodAt (P : ℚ → Prop) (marked : Bool) (m : Mem) (g : ℕ) (t : Mem) : Prop :=
  t.AllData P ∧ Frame m t ∧ t.index 0 = g ∧ t.index 4 = entry m (g*m.index 62) ∧
  t.index 14 = valueCell m g ∧ t.index 16 = markCell m g ∧ t.data 12 = 0 ∧
  (marked = false → t.data 10 = 0) ∧
  (∀ j < g, t.data (valueCell m j) = (ofLex (bestPrefix marked m j (m.index 62))).1 ∧
    t.data (markCell m j) = (ofLex (bestPrefix marked m j (m.index 62))).2)

private theorem values_ne {m : Mem} {a b : ℕ} (h : a ≠ b) : valueCell m a ≠ valueCell m b := by
  unfold valueCell V5CutoffRAM.cell
  omega
private theorem marks_ne {m : Mem} {a b : ℕ} (h : a ≠ b) : markCell m a ≠ markCell m b := by
  unfold markCell V5CutoffRAM.cell
  omega

private theorem good_eval {P : ℚ → Prop} {m t : Mem} {marked : Bool} (layout : Layout m)
    (safe : Safe P m) {g : ℕ} (hg : g < m.index 50) (state : GoodAt P marked m g t) :
    ∃ u k, k ≤ 10 + 35*m.index 62 ∧ E P (goodStep marked) t k u ∧
      GoodAt P marked m (g+1) (u.putIndex 0 (u.index 0+1)) := by
  obtain ⟨st,fr,h0,h4,h14,h16,z12,z10,written⟩ := state
  obtain ⟨v, scan, q, p4, hk, hm⟩ := one_good_eval marked layout safe fr hg st z12 z10 h4
  have vx : v.index 14 = valueCell m g := (q.2 14 (by simp [IndexKeep])).trans h14
  have vy : v.index 16 = markCell m g := (q.2 16 (by simp [IndexKeep])).trans h16
  have hx : v.index 14 ≠ 2 := by rw [vx]; have := layout.values g hg; omega
  have hxy : v.index 14 ≠ v.index 16 := by rw [vx,vy]; exact layout.disjoint g hg g hg
  obtain ⟨u, store, write₁,write₂,outside, p14,p16,iout⟩ := store_eval scan.safe hx hxy
  have hd (r : ℕ) (hr : r ≠ valueCell m g) (hr' : r ≠ markCell m g) (hkeep : DataKeep r) :
      u.data r = t.data r := by
    rw [outside r (vx ▸ hr) (vy ▸ hr'), q.1 r hkeep]
  obtain ⟨k,hk₀,run⟩ := scan.seq (exactSteps store)
  have hcost : k ≤ 10+35*(m.index 62) := by omega
  have newFrame : Frame m (u.putIndex 0 (u.index 0+1)) := by
    refine frame_trans fr ?_ ?_
    · intro r hr; exact hd r (hr.2.1 g hg) (hr.2.2 g hg) (data_keep hr.1)
    · intro r hr
      have a0 := kept_ne hr (by decide : 0 % 2 = 0 ∧ 0 < 26)
      have a14 := kept_ne hr (by decide : 14 % 2 = 0 ∧ 14 < 26)
      have a16 := kept_ne hr (by decide : 16 % 2 = 0 ∧ 16 < 26)
      rw [putIndex_ne _ a0, iout r a14 a16, q.2 r (index_keep hr)]
  have u0 : u.index 0 = g := by rw [iout 0 (by decide) (by decide), q.2 0 (by simp [IndexKeep]), h0]
  have u4 : u.index 4 = entry m ((g+1)*m.index 62) := by rw [iout 4 (by decide) (by decide), p4]
  have h12 : u.data 12 = 0 := by
    have a := layout.values g hg
    have b := layout.marks g hg
    exact (hd 12 (by omega) (by omega) (by simp [DataKeep])).trans z12
  have h10' : marked = false → u.data 10 = 0 := by
    intro hz
    have a := layout.values g hg
    have b := layout.marks g hg
    rw [outside 10 (by rw [vx]; omega) (by rw [vy]; omega), hm hz]
  refine ⟨u,k,hcost,assoc_eval run,run.safe_end,newFrame, by simp [u0], ?_, ?_, ?_, h12,h10',?_⟩
  · simpa [putIndex_ne (r := 4) (j := 0)] using u4
  · simpa [putIndex_ne (r := 14) (j := 0), vx, valueCell, V5CutoffRAM.cell, Nat.mul_succ, Nat.add_assoc] using p14
  · simpa [putIndex_ne (r := 16) (j := 0), vy, markCell, V5CutoffRAM.cell, Nat.mul_succ, Nat.add_assoc] using p16
  · intro j hj
    by_cases eq : j = g
    · subst j
      refine ⟨?_, ?_⟩
      · rw [data_index, ← vx, write₁, ← hk]; rfl
      · rw [data_index, ← vy, write₂, ← hk]; rfl
    · have hj' : j < g := by omega
      obtain ⟨hv,hm'⟩ := written j hj'
      have keepv : DataKeep (valueCell m j) := data_keep (Or.inr ((by decide : 26 ≤ 64).trans (layout.values j (hj'.trans hg))))
      have keepm : DataKeep (markCell m j) := data_keep (Or.inr ((by decide : 26 ≤ 64).trans (layout.marks j (hj'.trans hg))))
      refine ⟨(hd _ (values_ne eq) (layout.disjoint j (hj'.trans hg) g hg) keepv).trans hv,
        (hd _ (layout.disjoint g hg j (hj'.trans hg)).symm (marks_ne eq) keepm).trans hm'⟩

private def beginState (m : Mem) : Mem :=
  ((((m.putData 10 0).putData 12 0).putIndex 4 (m.index 60)).putIndex 14 (m.index 52)).putIndex 16
    (m.index 54)

private theorem begin_eval {P : ℚ → Prop} {m : Mem} (safe : Safe P m) :
    E P (.straight [.const 10 0, .const 12 0, .addrCopy 4 60, .addrCopy 14 52, .addrCopy 16 54]) m 5
      (beginState m) := by
  have a := const_op safe.input 10 0 safe.zero
  have b := const_op a.safe_end 12 0 safe.zero
  have c := addr_op b.safe_end 4 60
  have d := addr_op c.safe_end 14 52
  have e := addr_op d.safe_end 16 54
  simpa [Block.straight,beginState,Memory.putIndex,Memory.putData] using
    a.seq (b.seq (c.seq (d.seq (e.seq (Eval.skip e.safe_end)))))

theorem prepare_correct (marked : Bool) (m : Mem) (P : ℚ → Prop) (layout : Layout m) (safe : Safe P m) :
    ∃ t, (Callable.Fragment.ofBlock (prepare marked)).Run P m (prepareCost (m.index 50) (m.index 62)) t ∧
      Ready marked m t := by
  let w := beginState m
  have first := begin_eval safe
  have init : GoodAt P marked m 0 (w.putIndex 0 0) := by
    refine ⟨first.safe_end, ⟨?_,?_⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have h10 := kept_ne hq.1 (by decide : 10 % 2 = 0 ∧ 10 < 26)
      have h12 := kept_ne hq.1 (by decide : 12 % 2 = 0 ∧ 12 < 26)
      simp [w,beginState,putData_ne,h10,h12]
    · intro q hq
      have h0 := kept_ne hq (by decide : 0 % 2 = 0 ∧ 0 < 26)
      have h4 := kept_ne hq (by decide : 4 % 2 = 0 ∧ 4 < 26)
      have h14 := kept_ne hq (by decide : 14 % 2 = 0 ∧ 14 < 26)
      have h16 := kept_ne hq (by decide : 16 % 2 = 0 ∧ 16 < 26)
      simp [w,beginState,putIndex_ne,h0,h4,h14,h16]
    · simp [w,beginState,Memory.putIndex,entry]
    · simp [w,beginState,Memory.putIndex,valueCell,V5CutoffRAM.cell]
    · simp [w,beginState,Memory.putIndex,markCell,V5CutoffRAM.cell]
    · simp [w,beginState]
    · simp [w,beginState,Memory.putData]
    · intro j hj; omega
  have shape : ∀ j t, GoodAt P marked m j t → t.AllData P ∧ t.index 0 = j ∧ t.index 50 = m.index 50 := by
    intro j t ht
    exact ⟨ht.1,ht.2.2.1,ht.2.1.2 50 (Or.inr (by decide))⟩
  obtain ⟨t,k,hk,run,ht⟩ := Eval.forRange_invariant 0 50 (m.index 50) (10+35*m.index 62)
    (GoodAt P marked m) w first.safe_end init shape (fun _ hj _ ht => good_eval layout safe hj ht)
  have hcost : 5+k ≤ prepareCost (m.index 50) (m.index 62) := by
    rw [show 10+35*m.index 62+3 = 13+35*m.index 62 from by omega] at hk
    unfold prepareCost; omega
  obtain ⟨_,hf,_,_,_,_,_,_,hw⟩ := ht
  exact ⟨t, (Callable.Fragment.Run.ofBlock (first.seq run)).mono hcost, ⟨hf,hw⟩⟩

private theorem level_above_floor (marked : Bool) (m : Mem)
    (sep : ∀ k < m.index 50 * m.index 62, flag m k → floor m < leaf marked m k)
    (g : ℕ) (x : Key) (hx : level marked m g = ↑x) : floor m < x := by
  unfold level at hx
  by_cases hg : g < m.index 50
  · rw [ite_eq_left hg] at hx
    by_cases hr : (Finset.range (m.index 62)).Nonempty
    · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (Finset.range (m.index 62)) hr
        (fun j => if flag m (g*m.index 62+j) then (↑(leaf marked m (g*m.index 62+j)) : WithBot Key) else ⊥)
      rw [hx] at he
      by_cases hf : flag m (g*m.index 62+j)
      · rw [ite_eq_left hf, WithBot.coe_inj] at he
        rw [he]; exact sep _ (record_index hg (Finset.mem_range.mp hj)) hf
      · simp [hf] at he
    · rw [Finset.not_nonempty_iff_eq_empty.mp hr] at hx
      simp at hx
  · simp [hg] at hx

private theorem packed_max (f k : Key) (x : WithBot Key) (h : f ≤ k) :
    V5CutoffRAM.packLevel f (max x (↑k : WithBot Key)) =
      max (V5CutoffRAM.packLevel f x) (↑k : WithBot Key) := by
  cases x using WithBot.recBotCoe with
  | bot =>
    simp [V5CutoffRAM.packLevel, max_eq_right (bot_le : (⊥ : WithBot Key) ≤ ↑k),
      max_eq_right (WithBot.coe_le_coe.mpr h)]
  | coe a =>
    by_cases ha : a ≤ k
    · simp [V5CutoffRAM.packLevel, max_eq_right (WithBot.coe_le_coe.mpr ha)]
    · simp [V5CutoffRAM.packLevel, max_eq_left (WithBot.coe_le_coe.mpr (le_of_not_ge ha))]

private theorem packed_level (marked : Bool) (m : Mem)
    (sep : ∀ k < m.index 50 * m.index 62, flag m k → floor m < leaf marked m k)
    {g : ℕ} (hg : g < m.index 50) :
    V5CutoffRAM.packLevel (floor m) (level marked m g) =
      (↑(bestPrefix marked m g (m.index 62)) : WithBot Key) := by
  let f (j : ℕ) : WithBot Key :=
    if flag m (g*m.index 62+j) then ↑(leaf marked m (g*m.index 62+j)) else ⊥
  have h (j : ℕ) (hj : j ≤ m.index 62) :
      V5CutoffRAM.packLevel (floor m) ((Finset.range j).sup f) =
        (↑(bestPrefix marked m g j) : WithBot Key) := by
    induction j with
    | zero => simp [V5CutoffRAM.packLevel,bestPrefix]
    | succ j ih =>
      rw [Finset.range_add_one, Finset.sup_insert]
      simp only [bestPrefix]
      rw [max_comm (f j)]
      by_cases hf : flag m (g*m.index 62+j)
      · simp only [f, ite_eq_left hf]
        rw [packed_max _ _ _ (sep _ (record_index hg (by omega)) hf).le, ih (by omega), WithBot.coe_max]
      · simp [f,hf,ih (by omega : j ≤ m.index 62), max_eq_left bot_le]
  exact (by simpa [level,hg,f] using h (m.index 62) le_rfl)

private theorem least_mem {level : ℕ → WithBot Key} {goods : List ℕ} {j : ℕ}
    (h : V5Cutoff.least level goods = some j) : j ∈ goods := by
  induction goods generalizing j with
  | nil => simp [V5Cutoff.least] at h
  | cons i goods ih =>
    cases h' : V5Cutoff.least level goods with
    | none =>
      have he : i = j := by simpa [V5Cutoff.least,h'] using h
      subst j; exact List.mem_cons_self
    | some k =>
      by_cases hc : level i ≤ level k
      · have he : i = j := by simpa [V5Cutoff.least,h',hc] using h
        subst j; exact List.mem_cons_self
      · have he : k = j := by simpa [V5Cutoff.least,h',hc] using h
        subst j; exact List.mem_cons_of_mem _ (ih h')

private theorem search_congr_on (goods : List ℕ) (P Q : Finset ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (a b : ℕ → WithBot Key)
    (hl : ∀ i ∈ goods, a i = b i) (hp : ∀ S ⊆ goods.toFinset, P S ↔ Q S) :
    V5Cutoff.search goods P a = V5Cutoff.search goods Q b := by
  have hq : V5Cutoff.qualifying goods P a = V5Cutoff.qualifying goods Q a := by
    unfold V5Cutoff.qualifying
    apply List.filter_congr
    intro g _
    have hs : cutoff goods.toFinset a g ⊆ goods.toFinset := fun j hj => (Finset.mem_filter.mp hj).1
    simp only [decide_eq_decide]
    exact hp _ hs
  have hsel : V5Cutoff.select goods P a = V5Cutoff.select goods Q b := by
    calc
      _ = V5Cutoff.select goods Q a := by unfold V5Cutoff.select; rw [hq]
      _ = _ := V5Cutoff.select_congr goods Q a b (fun g hg j hj => by rw [hl g hg,hl j hj])
  unfold V5Cutoff.search
  rw [← hsel]
  cases hs : V5Cutoff.select goods P a with
  | none => rfl
  | some j =>
    have hm := least_mem hs
    have hj : j ∈ goods := List.mem_of_mem_filter hm
    simp [hl j hj]

def prefixTotal (m : Mem) (S : Finset ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if i ∈ S then V5CutoffRAM.weight 2 m i else 0

/-- Bounds for arithmetic using only the current row's coefficients. -/
structure Operands (P : ℚ → Prop) (strict : Bool) (m : Mem) : Prop where
  one : P 1
  sums : ∀ S j, j ≤ m.index 50 → P (prefixTotal m S j)
  powers : ∀ S j, j ≤ V5CutoffRAM.power strict m →
    P (prefixTotal m S (m.index 50) ^ j)
  scores : ∀ S, P (V5CutoffRAM.score strict m (prefixTotal m S (m.index 50)))

theorem operands_of_width (m : Mem) (strict : Bool) (B W : ℕ)
    (wide : V5CutoffRAM.width B (m.index 50) (m.index 58) ≤ W)
    (weight : ∀ i < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m i ∧
      ratBits (V5CutoffRAM.weight 2 m i) ≤ B)
    (factor : ratBits (m.data 50) ≤ B) : Operands (fun q => ratBits q ≤ W) strict m := by
  let n := m.index 50
  let e := m.index 58
  let H := B * (n + 1) + n
  have sumH (S : Finset ℕ) (j : ℕ) (hj : j ≤ n) :
      V5RamSize.Height H (prefixTotal m S j) := by
    unfold prefixTotal
    refine V5RamSize.Height.mono (V5RamSize.height_sum_nonneg _ _ (L := B) ?_) ?_
    · intro i hi
      by_cases hm : i ∈ S
      · obtain ⟨hn, hw⟩ := weight i ((Finset.mem_range.mp hi).trans_le hj)
        simpa [hm] using And.intro hn (V5RamSize.height_of_ratBits hw)
      · have h0 : V5RamSize.Height 0 (0 : ℚ) := by unfold V5RamSize.Height; decide
        simpa [hm] using And.intro (le_refl (0 : ℚ)) (h0.mono (Nat.zero_le B))
    · simp only [Finset.card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_left B (Nat.add_le_add_right hj 1)) hj
  have hexp : V5CutoffRAM.power strict m ≤ e + 1 := by cases strict <;> simp [V5CutoffRAM.power, e]
  have powerH (S : Finset ℕ) (j : ℕ) (hj : j ≤ V5CutoffRAM.power strict m) :
      V5RamSize.Height (H * (e + 1)) (prefixTotal m S n ^ j) :=
    (sumH S n le_rfl).pow_le (hj.trans hexp)
  have swell : H ≤ H * (e + 1) := by rw [Nat.mul_succ]; omega
  have wide' : 3 + 2 * (B + H * (e + 1)) ≤ W := wide
  refine ⟨(show ratBits (1 : ℚ) = 3 by decide).le.trans (by omega), ?_, ?_, ?_⟩
  · intro S j hj
    exact (sumH S j hj).ratBits.trans (by omega)
  · intro S j hj
    exact (powerH S j hj).ratBits.trans (by omega)
  · intro S
    exact ((V5RamSize.height_of_ratBits factor).mul (powerH S _ le_rfl)).ratBits.trans wide'

theorem prepared_cutoff (marked strict : Bool) (m t : Mem) (P : ℚ → Prop) (layout : Layout m)
    (safe : Safe P m) (arithmetic : Operands P strict m) (hfactor : 0 ≤ m.data 50)
    (weights : ∀ i < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m i)
    (hfloor : floor m ≤ V5CutoffRAM.ReadKey m 52 54)
    (separated : ∀ k < m.index 50 * m.index 62, flag m k → floor m < leaf marked m k) 
    (ready : Ready marked m t) (live : t.AllData P) :
    V5CutoffRAM.Layout 2 t ∧ V5CutoffRAM.Safe P 2 strict t ∧
      (↑(↑(V5CutoffRAM.result 2 strict t) : WithBot Key) : V5Cutoff.Extended Key) =
        rowValue marked strict m := by
  let n := m.index 50
  let e := m.index 58
  have idx (a : ℕ) (ha : 26 ≤ a) : t.index a = m.index a := ready.frame.2 a (.inr ha)
  have scalar (a : ℕ) (ha : 26 ≤ a) (ha' : a < 64) : t.data a = m.data a :=
    ready.frame.1 a (small_protected m layout (.inr ha) ha')
  have eqCell (a : ℕ) (ha : 26 ≤ a) (g : ℕ) : V5CutoffRAM.cell 2 t a g = V5CutoffRAM.cell 2 m a g := by
    unfold V5CutoffRAM.cell; rw [idx a ha]
  have hN : t.index 50 = n := idx 50 (by decide)
  have hE : t.index 58 = e := idx 58 (by decide)
  have cw (g : ℕ) (hg : g < n) : V5CutoffRAM.weight 2 t g = V5CutoffRAM.weight 2 m g := by
    unfold V5CutoffRAM.weight
    rw [eqCell 56 (by decide), ready.frame.1 _ (layout.weights g hg)]
  have lay : V5CutoffRAM.Layout 2 t := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro j hj
      rw [eqCell 52 (by decide)]
      exact .inr ((by decide : 26 ≤ 64).trans (layout.values j (by simpa only [hN] using hj)))
    · intro j hj
      rw [eqCell 54 (by decide)]
      exact .inr ((by decide : 26 ≤ 64).trans (layout.marks j (by simpa only [hN] using hj)))
    · intro j hj
      rw [eqCell 56 (by decide)]
      exact (layout.weights j (by simpa only [hN] using hj)).1
  have wgt : ∀ j < t.index 50, 0 ≤ V5CutoffRAM.weight 2 t j := by
    intro j hj
    have hm : j < n := by simpa only [hN] using hj
    rw [cw j hm]; exact weights j hm
  let enabled (x : Key) := (Finset.range n).filter fun g => V5CutoffRAM.key 2 t g ≤ x
  have total (x : Key) (j : ℕ) (hj : j ≤ n) :
      V5CutoffRAM.total 2 t x j = prefixTotal m (enabled x) j := by
    unfold V5CutoffRAM.total prefixTotal
    apply Finset.sum_congr rfl
    intro g hg
    have hgn := (Finset.mem_range.mp hg).trans_le hj
    simp [enabled, hgn, cw g hgn]
  have power : V5CutoffRAM.power strict t = V5CutoffRAM.power strict m := by
    simp [V5CutoffRAM.power, hE, e]
  have sb : V5CutoffRAM.Safe P 2 strict t := by
    refine ⟨live, safe.zero, arithmetic.one, ?_, ?_, ?_⟩
    · intro i _ j hj
      rw [hN] at hj
      rw [total _ j hj]
      exact arithmetic.sums _ _ hj
    · intro i _ j hj
      rw [hN, total _ n le_rfl]
      exact arithmetic.powers _ _ (power ▸ hj)
    · intro i _
      rw [hN, total _ n le_rfl, V5CutoffRAM.score, power, scalar 50 (by decide) (by decide)]
      exact arithmetic.scores _
  refine ⟨lay,sb,?_⟩
  rw [V5CutoffRAM.cutoff_agreement 2 strict t (by rw [scalar 50 (by decide) (by decide)]; exact hfactor) wgt]
  have keys (a b : ℕ) (ha : 26 ≤ a) (ha' : a < 64) (hb : 26 ≤ b) (hb' : b < 64) :
      V5CutoffRAM.ReadKey t a b = V5CutoffRAM.ReadKey m a b := by
    simp [V5CutoffRAM.ReadKey, scalar a ha ha', scalar b hb hb']
  rw [keys 56 58 (by decide) (by decide) (by decide) (by decide),
      keys 52 54 (by decide) (by decide) (by decide) (by decide), hN]
  have lv (i : ℕ) (hi : i ∈ List.range n) :
      (↑(V5CutoffRAM.key 2 t i) : WithBot Key) = V5CutoffRAM.packLevel (floor m) (level marked m i) := by
    have hi' := List.mem_range.mp hi
    rw [packed_level marked m separated hi']
    apply WithBot.coe_inj.mpr
    obtain ⟨hv,hm⟩ := ready.levels i hi'
    unfold V5CutoffRAM.key V5CutoffRAM.ReadKey
    rw [eqCell 52 (by decide), eqCell 54 (by decide)]
    change toLex (t.data (valueCell m i), t.data (markCell m i)) = _
    rw [hv,hm]
    exact toLex.apply_symm_apply _
  have pred (S : Finset ℕ) (hs : S ⊆ (List.range n).toFinset) :
      V5CutoffRAM.bundle 2 strict t S ↔ V5CutoffRAM.bundle 2 strict m S := by
    have total : (∑ j ∈ S, V5CutoffRAM.weight 2 t j) = ∑ j ∈ S, V5CutoffRAM.weight 2 m j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact cw j (List.mem_range.mp (List.mem_toFinset.mp (hs hj)))
    simp [V5CutoffRAM.bundle,V5CutoffRAM.accepts,V5CutoffRAM.score,V5CutoffRAM.power,
      total, scalar 50 (by decide) (by decide), hE, e]
  rw [search_congr_on (List.range n) _ _ (fun i => ↑(V5CutoffRAM.key 2 t i))
    (fun i => V5CutoffRAM.packLevel (floor m) (level marked m i)) lv pred]
  exact V5CutoffRAM.floor_agreement (List.range n) (V5CutoffRAM.bundle 2 strict m) (level marked m)
    (floor m) (V5CutoffRAM.ReadKey m 52 54) (V5CutoffRAM.ReadKey m 56 58) hfloor
    (level_above_floor marked m separated)

theorem row_correct_of_operands (marked strict : Bool) (m : Mem) (P : ℚ → Prop) (layout : Layout m)
    (safe : Safe P m) (arithmetic : Operands P strict m) (hfactor : 0 ≤ m.data 50)
    (weights : ∀ i < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m i)
    (hfloor : floor m ≤ V5CutoffRAM.ReadKey m 52 54)
    (separated : ∀ k < m.index 50 * m.index 62, flag m k → floor m < leaf marked m k) :
    ∃ out, (fragment marked strict).Run P m (cost (m.index 50) (m.index 62) (m.index 58) strict) out ∧
      (↑(↑(V5CutoffRAM.ReadKey out 0 2) : WithBot Key) : V5Cutoff.Extended Key) = rowValue marked strict m ∧
      Frame m out := by
  obtain ⟨t, pre, ready⟩ := prepare_correct marked m P layout safe
  obtain ⟨lay, sb, eval⟩ := prepared_cutoff marked strict m t P layout safe arithmetic hfactor
    weights hfloor separated ready pre.safe_end
  obtain ⟨out, run, output, hframe⟩ := V5CutoffRAM.row_correct lay sb
  rw [ready.frame.2 50 (.inr (by decide)), ready.frame.2 58 (.inr (by decide))] at run
  exact ⟨out,pre.seq run,by rw [output,eval],frame_trans ready.frame (fun q hq => hframe.1 q hq.1) hframe.2⟩

theorem row_correct (marked strict : Bool) (m : Mem) (B : ℕ) (layout : Layout m)
    (input : m.AllData (fun q => ratBits q ≤ B)) (hfactor : 0 ≤ m.data 50)
    (weights : ∀ i < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m i)
    (hfloor : floor m ≤ V5CutoffRAM.ReadKey m 52 54)
    (separated : ∀ k < m.index 50 * m.index 62, flag m k → floor m < leaf marked m k) :
    let B' := 3 + 2 * (B+B+1)
    ∃ out, (fragment marked strict).Run (fun q => ratBits q ≤ V5CutoffRAM.width B' (m.index 50) (m.index 58))
        m (cost (m.index 50) (m.index 62) (m.index 58) strict) out ∧
      (↑(↑(V5CutoffRAM.ReadKey out 0 2) : WithBot Key) : V5Cutoff.Extended Key) = rowValue marked strict m ∧
      Frame m out := by
  let B' := 3+2*(B+B+1)
  let W := V5CutoffRAM.width B' (m.index 50) (m.index 58)
  have b0 : B ≤ B' := by dsimp [B']; omega
  have bh : 3 ≤ B' := by dsimp [B']; omega
  have wide : B' ≤ W := by unfold W V5CutoffRAM.width; omega
  have safe : Safe (fun q => ratBits q ≤ W) m := by
    refine ⟨fun q => ((input q).trans b0).trans wide, (show ratBits (0 : ℚ) = 3 by decide).le.trans
      (bh.trans wide), ?_⟩
    intro j _ _
    have a := V5RamSize.height_of_ratBits (input (m.index (entry m j)))
    have b := V5RamSize.height_of_ratBits (input (entry m j))
    exact (a.add b).ratBits.trans wide
  exact row_correct_of_operands marked strict m _ layout safe
    (operands_of_width m strict B' W le_rfl (fun i hi => ⟨weights i hi, (input _).trans b0⟩)
      ((input _).trans b0)) hfactor weights hfloor separated

instance fragment_fixedAccess (marked strict : Bool) : Callable.Fragment.FixedAccess (fragment marked strict) := by
  unfold fragment
  infer_instance

instance batch_fixedAccess (marked strict : Bool) (setup commit : Callable.Fragment)
    [Callable.Fragment.FixedAccess setup] [Callable.Fragment.FixedAccess commit] :
    Callable.Fragment.FixedAccess (batch marked strict setup commit) := by
  unfold batch
  infer_instance

theorem batch_correct (marked strict : Bool) (setup commit : Callable.Fragment)
    (P : ℚ → Prop) (I : ℕ → Mem → Prop) (m : Mem) (n p r c : ℕ)
    (safe : m.AllData P) (initial : I 0 (m.putIndex 80 0))
    (shape : ∀ i t, I i t → t.AllData P ∧ t.index 80 = i ∧ t.index 82 = n)
    (step : ∀ i < n, ∀ t, I i t → ∃ a b u, setup.Run P t p a ∧
      (fragment marked strict).Run P a r b ∧ commit.Run P b c u ∧
      I (i+1) (u.putIndex 80 (u.index 80+1))) :
    ∃ t, (batch marked strict setup commit).Run P m (n*(p+r+c+3)+2) t ∧ I n t := by
  apply Callable.Fragment.Run.forRange_invariant 80 82 n (p+r+c) _ I m safe initial shape
  intro i hi t ht
  obtain ⟨a,b,u,ha,hb,hc,hu⟩ := step i hi t ht
  exact ⟨u,(ha.seq hb).seq hc,hu⟩

end EF1FPO.V5RivalLevelsRAM
