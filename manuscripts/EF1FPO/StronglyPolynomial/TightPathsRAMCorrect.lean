import EF1FPO.StronglyPolynomial.TightPathsRAMCorrectModel
import EF1FPO.StronglyPolynomial.TightPathsRAMProbe

/-! Native refinement lemmas for the fixed tight-path code. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Correct

open OAI.Optimization.LinearProgramming RAM Block.Eval

private theorem scratch_add (R : Ports) (i : ℕ) (h : i ≤ 26) : Scratch R (R.scratch+i) :=
  ⟨by omega, by omega⟩

private theorem forest_row (R : Ports) (m : Mem) (n i : ℕ) (hi : i ≤ n) :
    ForestCell R m n (row R m i) := by
  unfold ForestCell row
  omega

private theorem DiscoverFrame.refl (R : Ports) (m : Mem) (n : ℕ) : DiscoverFrame R m m n :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem DiscoverFrame.putIndex {R : Ports} {m z : Mem} {n i x : ℕ}
    (h : DiscoverFrame R m z n) (hi : DiscoverWrite R m n i) :
    DiscoverFrame R m (z.putIndex i x) n := by
  refine ⟨?_, h.val⟩
  intro j hj
  have hne : j ≠ i := fun e => hj (e ▸ hi)
  exact (Memory.putIndex_ne z hne x).trans (h.idx j hj)

private theorem DiscoverFrame.putScalar {R : Ports} {m z : Mem} {n i : ℕ} {x : ℚ}
    (h : DiscoverFrame R m z n) (hi : ScalarWrite R i) : DiscoverFrame R m (z.putData i x) n := by
  refine ⟨h.idx, ?_⟩
  intro j hj
  have hne : j ≠ i := fun e => hj (e ▸ hi)
  exact (Memory.putData_ne z hne x).trans (h.val j hj)

private theorem safe_zero {R : Ports} {m : Mem} {W : ℕ} (hs : Safe W m) (hw : 3 ≤ W) :
    Safe W (m.putData R.scalar 0) := by
  intro j
  by_cases h : j = R.scalar
  · subst j
    simpa [ratBits] using hw
  · rw [Memory.putData_ne _ h]
    exact hs j

private structure SetupInv (R : Ports) (m : Mem) (n W j : ℕ) (t : Mem) : Prop where
  safe : Safe W t
  frame : DiscoverFrame R m t n
  count : t.index (R.scratch+4) = j
  cursor : t.index (R.scratch+3) = row R m j
  zero : t.index R.scratch = 0
  one : t.index (R.scratch+1) = 1
  terminal : t.index (R.scratch+2) = row R m 0
  epoch : t.index (R.scratch+5) = 2
  scalar : t.data R.scalar = 0
  root : t.index (row R m 0) = 1
  empty : ∀ i : Fin n, i.val < j → t.index (row R m (i.val+1)) = 0

private theorem setupStart (R : Ports) (m : Mem) (n E W : ℕ)
    (h : DiscoverLayout R m n E) (hs : Safe W m) (hw : 3 ≤ W) :
    ∃ z, Eval W (.straight [.const R.scalar 0, .addrConst R.scratch 0,
      .addrConst (R.scratch+1) 1, .addrCopy (R.scratch+2) R.forest,
      .addrStore (R.scratch+2) (R.scratch+1), .addrCopy (R.scratch+3) (R.scratch+2),
      .addrConst (R.scratch+5) 2]) m 7 z ∧ SetupInv R m n W 0 (z.putIndex (R.scratch+4) 0) := by
  let a := R.scratch
  let f := row R m 0
  let u := m.putData R.scalar 0
  let v := u.putIndex a 0
  let w := v.putIndex (a+1) 1
  let x := w.putIndex (a+2) f
  let y := x.putIndex f 1
  let z := y.putIndex (a+3) f
  let o := z.putIndex (a+5) 2
  have hi : a+26 < f := by simpa [a,f,row] using h.rowsHigh
  have apart (i : ℕ) (hi' : i ≤ 26) : a+i ≠ f := by omega
  have far (i : ℕ) (hi' : i ≤ 26) : R.forest ≠ a+i := by
    intro eq
    apply h.forestFree
    rw [eq]
    exact .inl (scratch_add R i hi')
  have hd : Safe W u := safe_zero hs hw
  have wd : w.index R.forest = f := by
    unfold w v
    rw [Memory.putIndex_ne _ (far 1 (by decide)), Memory.putIndex_ne _ (show R.forest ≠ a from far 0 (by decide))]
    simp [u,f,row]
  have e₁ : Eval W (.op (.const R.scalar 0)) m 1 u := by
    exact op_const m R.scalar 0 hs hd
  have e₂ : Eval W (.op (.addrConst a 0)) u 1 v := op_addrConst u a 0 hd hd
  have e₃ : Eval W (.op (.addrConst (a+1) 1)) v 1 w := op_addrConst v _ 1 hd hd
  have e₄ : Eval W (.op (.addrCopy (a+2) R.forest)) w 1 x := by
    simpa only [wd,x] using op_addrCopy (safe := Safe W) w (a+2) R.forest hd hd
  have e₅ : Eval W (.op (.addrStore (a+2) (a+1))) x 1 y := by
    have h₁ : x.index (a+2) = f := by simp [x]
    have h₂ : x.index (a+1) = 1 := by
      rw [show x = w.putIndex (a+2) f from rfl, Memory.putIndex_ne _ (by omega : a+1 ≠ a+2)]
      simp [w]
    simpa only [h₁,h₂,y] using op_addrStore (safe := Safe W) x (a+2) (a+1) hd hd
  have e₆ : Eval W (.op (.addrCopy (a+3) (a+2))) y 1 z := by
    have h₁ : y.index (a+2) = f := by simp [y,x,apart 2 (by decide)]
    simpa only [h₁,z] using op_addrCopy (safe := Safe W) y (a+3) (a+2) hd hd
  have e₇ : Eval W (.op (.addrConst (a+5) 2)) z 1 o := op_addrConst z _ 2 hd hd
  have hf₀ : DiscoverFrame R m u n := (DiscoverFrame.refl R m n).putScalar ⟨le_rfl,by omega⟩
  have hf₁ : DiscoverFrame R m v n := hf₀.putIndex (.inl (scratch_add R 0 (by decide)))
  have hf₂ : DiscoverFrame R m w n := hf₁.putIndex (.inl (scratch_add R 1 (by decide)))
  have hf₃ : DiscoverFrame R m x n := hf₂.putIndex (.inl (scratch_add R 2 (by decide)))
  have hf₄ : DiscoverFrame R m y n := hf₃.putIndex (.inr (forest_row R m n 0 (by omega)))
  have hf₅ : DiscoverFrame R m z n := hf₄.putIndex (.inl (scratch_add R 3 (by decide)))
  have hf₆ : DiscoverFrame R m o n := hf₅.putIndex (.inl (scratch_add R 5 (by decide)))
  have keeps (i j : ℕ) (hij : i ≠ j) : a+i ≠ a+j := by omega
  refine ⟨o, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (.skip hd))))))),
    ⟨hd, hf₆.putIndex (.inl (scratch_add R 4 (by decide))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [a]
  · change (o.putIndex (a+4) 0).index (a+3) = f
    simp [o,z,keeps 3 4 (by decide),keeps 3 5 (by decide)]
  · change (o.putIndex (a+4) 0).index a = 0
    unfold o z y x w
    rw [Memory.putIndex_ne _ (show a ≠ a+4 from keeps 0 4 (by decide)), Memory.putIndex_ne _ (show a ≠ a+5 from keeps 0 5 (by decide)),
      Memory.putIndex_ne _ (show a ≠ a+3 from keeps 0 3 (by decide)), Memory.putIndex_ne _ (show a ≠ f from apart 0 (by decide)),
      Memory.putIndex_ne _ (show a ≠ a+2 from keeps 0 2 (by decide)), Memory.putIndex_ne _ (show a ≠ a+1 from keeps 0 1 (by decide))]
    simp [v]
  · change (o.putIndex (a+4) 0).index (a+1) = 1
    simp [o,z,y,x,w,apart 1 (by decide),keeps 1 2 (by decide),keeps 1 3 (by decide),
      keeps 1 4 (by decide),keeps 1 5 (by decide)]
  · change (o.putIndex (a+4) 0).index (a+2) = f
    simp [o,z,y,x,apart 2 (by decide),keeps 2 3 (by decide),keeps 2 4 (by decide),keeps 2 5 (by decide)]
  · change (o.putIndex (a+4) 0).index (a+5) = 2
    simp [o,keeps 5 4 (by decide)]
  · change u.data R.scalar = 0
    simp [u]
  · change (o.putIndex (a+4) 0).index f = 1
    simp [o,z,y,(apart 3 (by decide)).symm,(apart 4 (by decide)).symm,
      (apart 5 (by decide)).symm]
  · intro i hj
    omega

private theorem markRow (R : Ports) (m t : Mem) (n E W j : ℕ) (jlt : j < n)
    (hl : DiscoverLayout R m n E) (h : SetupInv R m n W j t) :
    ∃ u, Eval W (.straight (nextRow (R.scratch+3) ++ [.addrStore (R.scratch+3) R.scratch])) t 4 u ∧
      SetupInv R m n W (j+1) (u.putIndex (R.scratch+4) (u.index (R.scratch+4)+1)) := by
  let a := R.scratch
  let r := row R m (j+1)
  let p := t.putIndex (a+3) (t.index (a+3)+1)
  let q := p.putIndex (a+3) (p.index (a+3)+1)
  let v := q.putIndex (a+3) (q.index (a+3)+1)
  let u := v.putIndex r 0
  have hi : a+26 < r := by
    have hh := hl.rowsHigh
    simp only [r,row]
    omega
  have ac (i k : ℕ) (hh : i ≠ k) : a+i ≠ a+k := by omega
  have ar (i : ℕ) (hh : i ≤ 26) : a+i ≠ r := by omega
  have ah (i : ℕ) (hh : i ≠ 3) : v.index (a+i) = t.index (a+i) := by
    unfold v q p
    simp only [Memory.putIndex_ne _ (ac i 3 hh)]
  have vr : v.index (a+3) = r := by
    simp only [v,q,p,Memory.putIndex_same,a,h.cursor,r,row]
    omega
  have vu : v.index a = 0 := (ah 0 (by decide)).trans h.zero
  have nc : u.index (a+4) = j := by
    rw [show u = v.putIndex r 0 from rfl, Memory.putIndex_ne _ (ar 4 (by decide)), ah 4 (by decide)]
    exact h.count
  have e₁ : Eval W (.op (.incr (a+3) (a+3))) t 1 p := op_incr t _ _ h.safe h.safe
  have e₂ : Eval W (.op (.incr (a+3) (a+3))) p 1 q := op_incr p _ _ h.safe h.safe
  have e₃ : Eval W (.op (.incr (a+3) (a+3))) q 1 v := op_incr q _ _ h.safe h.safe
  have e₄ : Eval W (.op (.addrStore (a+3) a)) v 1 u := by
    simpa only [vr,vu,u] using op_addrStore (safe := Safe W) v (a+3) a h.safe h.safe
  have keep (i : ℕ) (i3 : i ≠ a+3) (i4 : i ≠ a+4) (ir : i ≠ r) :
      (u.putIndex (a+4) (u.index (a+4)+1)).index i = t.index i := by
    simp [u,v,q,p,i3,i4,ir]
  have fr₁ : DiscoverFrame R m p n := h.frame.putIndex (.inl (scratch_add R 3 (by decide)))
  have fr₂ : DiscoverFrame R m q n := fr₁.putIndex (.inl (scratch_add R 3 (by decide)))
  have fr₃ : DiscoverFrame R m v n := fr₂.putIndex (.inl (scratch_add R 3 (by decide)))
  have fr₄ : DiscoverFrame R m u n := fr₃.putIndex (.inr (forest_row R m n (j+1) (by omega)))
  refine ⟨u, e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip h.safe)))),
    ⟨h.safe,fr₄.putIndex (.inl (scratch_add R 4 (by decide))), ?_, ?_, ?_, ?_, ?_, ?_, h.scalar, ?_, ?_⟩⟩
  · simp [a,nc]
  · change (u.putIndex (a+4) (u.index (a+4)+1)).index (a+3) = r
    rw [Memory.putIndex_ne _ (ac 3 4 (by decide)), show u = v.putIndex r 0 from rfl,
      Memory.putIndex_ne _ (ar 3 (by decide)), vr]
  · exact (keep a (ac 0 3 (by decide)) (ac 0 4 (by decide)) (ar 0 (by decide))).trans h.zero
  · exact (keep (a+1) (ac 1 3 (by decide)) (ac 1 4 (by decide)) (ar 1 (by decide))).trans h.one
  · exact (keep (a+2) (ac 2 3 (by decide)) (ac 2 4 (by decide)) (ar 2 (by decide))).trans h.terminal
  · exact (keep (a+5) (ac 5 3 (by decide)) (ac 5 4 (by decide)) (ar 5 (by decide))).trans h.epoch
  · have hb := hl.rowsHigh
    have hh : row R m 0 ≠ r := by simp [row,r]
    exact (keep _ (by simp [row,a]; omega) (by simp [row,a]; omega) hh).trans h.root
  · intro i hij
    by_cases eq : i.val = j
    · have hrr : row R m (i.val+1) = r := by simp [r, eq]
      rw [hrr,Memory.putIndex_ne _ (ar 4 (by decide)).symm]
      simp [u]
    · have hlt : i.val < j := by omega
      let ri := row R m (i.val+1)
      have hb := hl.rowsHigh
      have hri : a+26 < ri := by simp [ri,row,a]; omega
      have hn : ri ≠ r := by simp [ri,r,row]; omega
      exact (keep ri (by omega) (by omega) hn).trans (h.empty i hlt)

theorem setup_correct (R : Ports) (m : Mem) (n E W : ℕ)
    (h : DiscoverLayout R m n E) (safe : Safe W m) (wide : 3 ≤ W) :
    ∃ t, Eval W (setup R) m (9+7*n) t ∧ SetupOut R m t n := by
  obtain ⟨z,ez,hz⟩ := setupStart R m n E W h safe wide
  obtain ⟨t,run,ht⟩ := Block.Eval.forRange_invariant_exact (safe := Safe W)
    (body := .straight (nextRow (R.scratch+3) ++ [.addrStore (R.scratch+3) R.scratch]))
    (R.scratch+4) 76 n 4 (SetupInv R m n W) z ez.safe_end hz
    (fun _ u hu => ⟨hu.safe,hu.count,(hu.frame.idx 76 h.sizeFree).trans h.dim⟩)
    (fun j hj u hu => markRow R m u n E W j hj h hu)
  refine ⟨t,?_,⟨ht.frame,ht.zero,ht.one,ht.terminal,ht.epoch,ht.scalar,ht.root,
    fun i => ht.empty i i.isLt⟩⟩
  have hr := ez.seq run
  have hc : 7 + (n * (4+3) + 2) = 9+7*n := by omega
  simpa only [setup,hc] using hr

private theorem words_correct (R : Ports) (m : Mem) (n W : ℕ) (ds : List ℕ) (b : ℕ)
    (v : Mem) (hs : Safe W v) (ff : DiscoverFrame R m v n)
    (cur : v.index (R.scratch+7) = b) (nodup : ds.Nodup)
    (dsOK : ∀ d ∈ ds, Scratch R d ∧ d ≠ R.scratch+7)
    (tape : ∀ j < ds.length, ¬ DiscoverWrite R m n (b+j)) :
    ∃ t, Eval W (.straight (ds.flatMap (word R.scratch))) v (2*ds.length) t ∧
      DiscoverFrame R m t n ∧ t.index (R.scratch+7) = b+ds.length ∧ t.data = v.data ∧
      (∀ j, j ≠ R.scratch+7 → j ∉ ds → t.index j = v.index j) ∧
      ∀ j (hj : j < ds.length), t.index ds[j] = m.index (b+j) := by
  let a := R.scratch
  induction ds generalizing b v with
  | nil =>
      exact ⟨v,.skip hs,ff,by simpa using cur,rfl,fun _ _ _ => rfl,
        fun j hj => False.elim (by simp at hj)⟩
  | cons d ds ih =>
      have dd := dsOK d List.mem_cons_self
      have nd := (List.nodup_cons.mp nodup)
      let u := v.putIndex d (m.index b)
      let w := u.putIndex (a+7) (b+1)
      have vb : v.index b = m.index b := ff.idx _ (by simpa using tape 0 (by simp))
      have a₁ : Eval W (.op (.addrLoad d (a+7))) v 1 u := by
        have cur' : v.index (a+7) = b := cur
        have load := op_addrLoad (safe := Safe W) v d (a+7) hs hs
        rw [cur',vb] at load
        exact load
      have ub : u.index (a+7) = b := by
        rw [show u = v.putIndex d (m.index b) from rfl, Memory.putIndex_ne _ dd.2.symm]
        exact cur
      have a₂ : Eval W (.op (.incr (a+7) (a+7))) u 1 w := by
        simpa only [ub,w] using op_incr (safe := Safe W) u (a+7) (a+7) hs hs
      have f₁ : DiscoverFrame R m u n := ff.putIndex (.inl dd.1)
      have f₂ : DiscoverFrame R m w n := f₁.putIndex (.inl (scratch_add R 7 (by decide)))
      have wc : w.index (a+7) = b+1 := by simp [w]
      obtain ⟨t, et, ft, ct, dt, rest, out⟩ := ih (b+1) w hs f₂ wc nd.2
        (fun d' hd' => dsOK d' (List.mem_cons_of_mem _ hd'))
        (fun j hj => by
          have h := tape (j+1) (by simpa using hj)
          simpa only [Nat.add_comm 1 j, Nat.add_assoc] using h)
      refine ⟨t,?_,ft,?_,dt,?_,?_⟩
      · have h := a₁.seq (a₂.seq et)
        have eq : 1+(1+2*ds.length) = 2*(d::ds).length := by simp <;> omega
        simpa only [List.flatMap_cons,word,List.cons_append,List.nil_append,Block.straight,eq] using h
      · simp only [List.length_cons] at ⊢
        omega
      · intro j jcur hj
        have hn : j ≠ d := fun e => hj (e ▸ List.mem_cons_self)
        have nr : j ∉ ds := fun e => hj (List.mem_cons_of_mem _ e)
        have ne : j ≠ a+7 := jcur
        exact (rest j jcur nr).trans ((Memory.putIndex_ne u ne _).trans (Memory.putIndex_ne v hn _))
      · intro j hj
        cases j with
        | zero =>
            have e : t.index d = m.index b := (rest d dd.2 nd.1).trans (by
              rw [show w = u.putIndex (a+7) (b+1) from rfl, Memory.putIndex_ne _ dd.2]
              simp [u])
            simpa using e
        | succ k =>
            have hk : k < ds.length := by simpa using hj
            simpa only [List.getElem_cons_succ, Nat.succ_eq_add_one, Nat.add_comm 1 k,
              Nat.add_assoc] using out k hk

/-- The six-load decoder reads consecutive packet words, preserving the
entire already-built forest and the read-only trial input. -/
theorem decode_correct (R : Ports) (m : Mem) (n W b : ℕ) (v : Mem)
    (hs : Safe W v) (ff : DiscoverFrame R m v n) (cur : v.index (R.scratch+7) = b)
    (tape : ∀ j < 6, ¬ DiscoverWrite R m n (b+j)) :
    ∃ t, Eval W (.straight (word R.scratch (R.scratch+9) ++ word R.scratch (R.scratch+10) ++
      word R.scratch (R.scratch+11) ++ word R.scratch (R.scratch+12) ++
      word R.scratch (R.scratch+13) ++ word R.scratch (R.scratch+14))) v 12 t ∧
      DiscoverFrame R m t n ∧ t.index (R.scratch+7) = b+6 ∧ t.data = v.data ∧
      (∀ j, (j < R.scratch+7 ∨ R.scratch+14 < j ∨ j = R.scratch+8) → t.index j = v.index j) ∧
      ∀ j < 6, t.index (R.scratch+9+j) = m.index (b+j) := by
  let a := R.scratch
  let ds := [a+9,a+10,a+11,a+12,a+13,a+14]
  have dsOK : ∀ d ∈ ds, Scratch R d ∧ d ≠ a+7 := by
    intro d hd
    simp [ds] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨scratch_add R _ (by decide),by omega⟩
  have nd : ds.Nodup := by
    simp [ds,List.nodup_cons] <;> omega
  obtain ⟨t,et,ft,ct,dt,rest,out⟩ := words_correct R m n W ds b v hs ff cur nd dsOK
    (by simpa [ds] using tape)
  refine ⟨t,?_,ft,ct,dt,?_,?_⟩
  · exact et
  · intro j hj
    exact rest j (by omega) (by simp [ds]; omega)
  · intro j hj
    have hj' : j < ds.length := hj
    have eq : ds[j] = a+9+j := by interval_cases j <;> rfl
    simpa only [eq] using out j hj'

end EF1FPO.V5TightPathsRAM.Correct
