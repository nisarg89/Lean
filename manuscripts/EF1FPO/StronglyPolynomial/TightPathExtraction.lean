import EF1FPO.StronglyPolynomial.TightPathsRAMCorrect
import EF1FPO.StronglyPolynomial.TightPathsRAMCorrectProbe

/-! Native discovery of the shortest-path forest from the flat primitive roster. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Correct

open OAI.Optimization.LinearProgramming RAM RAM.Callable

private theorem scratch_add (R : Ports) (k : ℕ) (hk : k ≤ 26) : Scratch R (R.scratch+k) := by
  unfold Scratch
  omega

private theorem vertex_high {R : Ports} {m : Mem} {n E : ℕ} (l : DiscoverLayout R m n E)
    (i : Option (Fin n)) : R.scratch + 26 < vertex R m i := by
  have hi := l.rowsHigh
  cases i <;> simp [vertex,row] <;> omega

private theorem vertex_cell {R : Ports} {m : Mem} {n : ℕ} (i : Option (Fin n)) (d : ℕ) (h : d < 3) :
    ForestCell R m n (vertex R m i + d) := by
  cases i with
  | none => simp [ForestCell,vertex,row]; omega
  | some i =>
    have hi := i.isLt
    simp [ForestCell,vertex,row]
    omega

private theorem vertex_disjoint {R : Ports} {m : Mem} {n : ℕ} (i j : Option (Fin n))
    (h : i ≠ j) (a b : ℕ) (ha : a < 3) (hb : b < 3) : vertex R m i+a ≠ vertex R m j+b := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j => simp [vertex,row]; omega
  | some i =>
    cases j with
    | none => simp [vertex,row]; omega
    | some j =>
      have ne : i.val ≠ j.val := fun e => h (congrArg some (Fin.ext e))
      simp [vertex,row]
      omega

private theorem getRoster? {n D : ℕ} (R : Ports) (m : Mem) (a enc : Fin D → ℕ)
    (xs : List (WireEdge n D)) (i j : ℕ) (hi : i < xs.length) (hj : j < 6) :
    (xs.flatMap (wire R m a enc))[6*i+j]? = (wire R m a enc xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero =>
      have h : j < (wire R m a enc e).length := by simpa [wire] using hj
      simpa only [List.flatMap_cons,Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero] using
        (List.getElem?_append_left (l₂ := es.flatMap (wire R m a enc)) h)
    | succ i =>
      have hi' : i < es.length := by simpa using hi
      rw [List.flatMap_cons, List.getElem?_append_right (by simp [wire]; omega)]
      have eq : 6*(i+1)+j - (wire R m a enc e).length = 6*i+j := by simp [wire]; omega
      simpa only [Nat.succ_eq_add_one,eq,List.getElem_cons_succ] using ih i hi'

private theorem readWire {n D : ℕ} (R : Ports) (m : Mem) (a enc : Fin D → ℕ)
    (xs : List (WireEdge n D)) (c : Fin D → ℤ) (roster : RosterInput R m xs a enc c)
    (i j : ℕ) (hi : i < xs.length) (hj : j < 6) :
    m.index (m.index R.edges + (6*i+j)) = (wire R m a enc xs[i])[j]'(by simpa [wire] using hj) := by
  have hw : j < (wire R m a enc xs[i]).length := by simpa [wire] using hj
  have e := (getRoster? R m a enc xs i j hi hj).trans (List.getElem?_eq_getElem hw)
  obtain ⟨len, eq⟩ := List.getElem?_eq_some_iff.mp e
  exact (roster.2.2 _ len).trans eq

private theorem bump_frame {R : Ports} {m t : Mem} {n : ℕ}
    (frame : DiscoverFrame R m t n) {j v : ℕ} (hj : DiscoverWrite R m n j) :
    DiscoverFrame R m (t.putIndex j v) n := by
  refine ⟨fun i hi => ?_, frame.val⟩
  exact (Memory.putIndex_ne _ (fun (e : i = j) => hi (e.symm ▸ hj)) _).trans (frame.idx i hi)

private theorem bump_forest {n D : ℕ} {R : Ports} {m t : Mem} {enc : Fin D → ℕ} {f : PointerForest n D}
    (forest : ForestOut R m t enc f) {k x : ℕ} (l : ∀ i : Option (Fin n), R.scratch+26 < vertex R m i)
    (hk : Scratch R k) (h0 : k ≠ R.scratch) (h1 : k ≠ R.scratch+1) (h2 : k ≠ R.scratch+2) :
    ForestOut R m (t.putIndex k x) enc f := by
  refine ⟨bump_frame forest.frame (.inl hk),?_,?_,?_,forest.scalar,?_,?_⟩
  · simpa [h0.symm] using forest.zero
  · simpa [h1.symm] using forest.one
  · simpa [h2.symm] using forest.terminal
  · intro i
    have hi := l i
    unfold Scratch at hk
    rw [Memory.putIndex_ne _ (by omega)]
    exact forest.ranks i
  · intro i rank edge he
    have h := forest.parent i rank edge he
    have hi := l (some i)
    unfold Scratch at hk
    rw [Memory.putIndex_ne _ (by omega),Memory.putIndex_ne _ (by omega)]
    exact h

private theorem decoded_forest {n D : ℕ} {R : Ports} {m t u : Mem} {enc : Fin D → ℕ} {f : PointerForest n D}
    (forest : ForestOut R m t enc f) (frame : DiscoverFrame R m u n) (data : u.data = t.data)
    (keep : ∀ j, j < R.scratch+7 ∨ R.scratch+14 < j ∨ j = R.scratch+8 → u.index j = t.index j)
    (l : ∀ i : Option (Fin n), R.scratch+26 < vertex R m i) : ForestOut R m u enc f := by
  refine ⟨frame,(keep _ (.inl (by omega))).trans forest.zero,
    (keep _ (.inl (by omega))).trans forest.one,(keep _ (.inl (by omega))).trans forest.terminal,
    ?_,?_,?_⟩
  · simpa [data] using forest.scalar
  · intro i
    have hi := l i
    exact (keep _ (.inr (.inl (by omega)))).trans (forest.ranks _)
  · intro i k e he
    have hi := l (some i)
    have p := forest.parent i k e he
    exact ⟨(keep _ (.inr (.inl (by omega)))).trans p.1,(keep _ (.inr (.inl (by omega)))).trans p.2⟩

private theorem new_forest {n D : ℕ} {R : Ports} {m u v : Mem} {enc : Fin D → ℕ}
    {c : Fin D → ℤ} {y : Fin n → ℤ} {f : PointerForest n D} (e : WireEdge n D) (epoch : ℕ)
    (forest : ForestOut R m u enc f) (lh : ∀ i : Option (Fin n), R.scratch+26 < vertex R m i)
    (atSrc : u.index (R.scratch+9) = vertex R m (some e.source))
    (atDst : u.index (R.scratch+10) = vertex R m e.target)
    (atName : u.index (R.scratch+14) = enc e.name)
    (atEpoch : u.index (R.scratch+5) = epoch)
    (effect : ProbeEffect R.scalar R.scratch u v
      (probeHit R.scratch u (y e.source) (e.target.elim 0 y) (c e.name))) :
    ForestOut R m v enc (chooseEdge c y epoch f e) ∧
    ∀ j, j ≤ R.scratch+8 → v.index j = u.index j := by
  let hit := probeHit R.scratch u (y e.source) (e.target.elim 0 y) (c e.name)
  have equiv : hit ↔ rank f (some e.source) = 0 ∧ 0 < rank f e.target ∧ rank f e.target < epoch ∧
      y e.source = e.target.elim 0 y + c e.name := by
    simp [hit,probeHit,atSrc,atDst,atEpoch,forest.ranks]
  have srcHigh := lh (some e.source)
  have keep (j : ℕ) (h15 : j ≠ R.scratch+15) (h16 : j ≠ R.scratch+16)
      (hcell : hit → j ≠ vertex R m (some e.source) ∧ j ≠ vertex R m (some e.source)+1 ∧
        j ≠ vertex R m (some e.source)+2) : v.index j = u.index j :=
    effect.keep j h15 h16 (fun h => by simpa [atSrc] using hcell h)
  have ctl (j : ℕ) (hj : j ≤ R.scratch+8) : v.index j = u.index j :=
    keep j (by omega) (by omega) (fun _ => ⟨by omega,by omega,by omega⟩)
  have frame : DiscoverFrame R m v n := by
    constructor
    · intro j hj
      have scratchFree : ¬ Scratch R j := fun h => hj (.inl h)
      have forestFree : ¬ ForestCell R m n j := fun h => hj (.inr h)
      have away (d : ℕ) (hd : d < 3) : j ≠ vertex R m (some e.source)+d :=
        fun h => forestFree (h.symm ▸ vertex_cell (some e.source) d hd)
      exact (keep j (fun h => scratchFree (h.symm ▸ scratch_add R _ (by decide)))
        (fun h => scratchFree (h.symm ▸ scratch_add R _ (by decide)))
        (fun _ => ⟨by simpa using away 0 (by decide),away 1 (by decide),away 2 (by decide)⟩)).trans
        (forest.frame.idx j hj)
    · intro j hj
      exact (effect.data j hj).trans (forest.frame.val _ hj)
  have valZero : v.data R.scalar = 0 := effect.scalarBase.trans forest.scalar
  refine ⟨⟨frame,(ctl _ (by omega)).trans forest.zero,
    (ctl _ (by omega)).trans forest.one,(ctl _ (by omega)).trans forest.terminal,valZero,?_,?_⟩,ctl⟩
  · intro i
    have hi := lh i
    by_cases h : hit
    · have write := effect.wrote h
      rw [atSrc,atDst,atEpoch,atName] at write
      rw [chooseEdge,ite_eq_left (equiv.mp h)]
      by_cases a : i = some e.source
      · subst i
        simpa [rank] using write.1
      · have apart (d : ℕ) (hd : d < 3) : vertex R m i ≠ vertex R m (some e.source)+d := by
          simpa using vertex_disjoint i (some e.source) a 0 d (by decide) hd
        rw [keep _ (by omega) (by omega)
          (fun _ => ⟨by simpa using apart 0 (by decide),apart 1 (by decide),apart 2 (by decide)⟩),forest.ranks]
        cases i with
        | none => rfl
        | some i =>
          have ne : i ≠ e.source := fun e => a (congrArg some e)
          simp [rank,Function.update_of_ne ne]
    · rw [chooseEdge,ite_eq_right (fun he => h (equiv.mpr he))]
      exact (keep _ (by omega) (by omega) (fun hh => (h hh).elim)).trans (forest.ranks i)
  · intro i k l hf
    have hi := lh (some i)
    by_cases hit' : hit
    · rw [chooseEdge,ite_eq_left (equiv.mp hit')] at hf
      by_cases same : i = e.source
      · subst i
        simp only [Function.update_self,Option.some.injEq,Prod.mk.injEq] at hf
        obtain ⟨rfl,rfl⟩ := hf
        have w := effect.wrote hit'
        simpa [atSrc,atDst,atName] using w.2
      · rw [Function.update_of_ne same] at hf
        have p := forest.parent i k l hf
        have ns : some i ≠ some e.source := fun h => same (Option.some.inj h)
        have hd (a : ℕ) (ha : a < 3) : v.index (vertex R m (some i)+a) = u.index (vertex R m (some i)+a) :=
          keep _ (by omega) (by omega) (fun _ => ⟨by simpa using vertex_disjoint (some i) (some e.source) ns a 0 ha (by decide),
            vertex_disjoint (some i) (some e.source) ns a 1 ha (by decide),
            vertex_disjoint (some i) (some e.source) ns a 2 ha (by decide)⟩)
        exact ⟨(hd 1 (by decide)).trans p.1,(hd 2 (by decide)).trans p.2⟩
    · rw [chooseEdge,ite_eq_right (fun he => hit' (equiv.mpr he))] at hf
      have p := forest.parent i k l hf
      exact ⟨(keep _ (by omega) (by omega) (fun h => (hit' h).elim)).trans p.1,
        (keep _ (by omega) (by omega) (fun h => (hit' h).elim)).trans p.2⟩

private theorem edge_step {n D B W : ℕ} (R : Ports) (m s : Mem) (xs : List (WireEdge n D))
    (costAddr enc : Fin D → ℕ) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (layout : DiscoverLayout R m n xs.length) (values : Values m y)
    (roster : RosterInput R m xs costAddr enc c) (safe : Safe W s) (wide : width B ≤ W)
    (valFree : ∀ i : Fin n, ¬ ScalarWrite R (m.index 74+i.val))
    (costFree : ∀ e, ¬ ScalarWrite R (costAddr e))
    (small : (∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (c e).natAbs ≤ 2^B)
    (f : PointerForest n D) (before : ForestOut R m s enc f) (i epoch : ℕ)
    (hi : i < xs.length) (position : s.index (R.scratch+7) = m.index R.edges + 6*i)
    (reading : s.index (R.scratch+5) = epoch) :
    ∃ t k, k ≤ 30 ∧ Eval W (edge R.scalar R.scratch) s k t ∧
      ForestOut R m t enc (chooseEdge c y epoch f xs[i]) ∧
      t.index (R.scratch+7) = m.index R.edges + 6*(i+1) ∧
      t.index (R.scratch+5) = epoch ∧ t.index (R.scratch+6) = s.index (R.scratch+6) ∧
      t.index (R.scratch+8) = s.index (R.scratch+8) := by
  let a := R.scratch
  let b := m.index R.edges + 6*i
  let e := xs[i]
  have tape (j : ℕ) (hj : j < 6) : ¬ DiscoverWrite R m n (b+j) := by
    simpa [b,Nat.add_assoc] using layout.wireFree (6*i+j) (by omega)
  obtain ⟨u, decode, frame, cursor, data, keep, regs⟩ := decode_correct R m n W b s safe before.frame position tape
  have forest := decoded_forest before frame data keep (vertex_high layout)
  have rd (j : ℕ) (hj : j < 6) : u.index (a+9+j) = (wire R m costAddr enc e)[j]'(by simp [wire]; exact hj) := by
    have same : m.index (b+j) = m.index (m.index R.edges+(6*i+j)) := by simp [b,Nat.add_assoc]
    exact (regs j hj).trans (same.trans (readWire R m costAddr enc xs c roster i j hi hj))
  have src : u.index (a+9) = vertex R m (some e.source) := by simpa [wire] using rd 0 (by decide)
  have dst : u.index (a+10) = vertex R m e.target := by simpa [wire,Nat.add_assoc] using rd 1 (by decide)
  have sVal : u.index (a+11) = valueAddr R m (some e.source) := by simpa [wire,Nat.add_assoc] using rd 2 (by decide)
  have dVal : u.index (a+12) = valueAddr R m e.target := by simpa [wire,Nat.add_assoc] using rd 3 (by decide)
  have cVal : u.index (a+13) = costAddr e.name := by simpa [wire,Nat.add_assoc] using rd 4 (by decide)
  have name : u.index (a+14) = enc e.name := by simpa [wire,Nat.add_assoc] using rd 5 (by decide)
  have val (j : Fin n) : u.data (m.index 74+j.val) = (y j : ℚ) :=
    (forest.frame.val _ (valFree j)).trans (values.2 j)
  have readSrc : u.data (u.index (a+11)) = (y e.source : ℚ) := sVal ▸ val e.source
  have readDst : u.data (u.index (a+12)) = ((e.target.elim 0 y : ℤ) : ℚ) := by
    rw [dVal]
    cases h : e.target with
    | none => simpa [h,valueAddr] using forest.scalar
    | some j => simpa [h,valueAddr] using val j
  have readCost : u.data (u.index (a+13)) = (c e.name : ℚ) :=
    cVal ▸ (forest.frame.val _ (costFree e.name)).trans (roster.2.1 e.name)
  have sourceHigh : a+26 < u.index (a+9) := by rw [src]; exact vertex_high layout _
  have targetHigh : a+26 < u.index (a+10) := by rw [dst]; exact vertex_high layout _
  have targetAway : u.index (a+12) ≠ R.scalar+1 := by
    rw [dVal]
    cases h : e.target with
    | none => simp [valueAddr,h]
    | some j =>
      have avoid := valFree j
      simp only [ScalarWrite] at avoid
      intro e
      apply avoid
      simp only [valueAddr,h] at e
      omega
  have costAway : u.index (a+13) ≠ R.scalar+1 ∧ u.index (a+13) ≠ R.scalar+2 := by
    rw [cVal]
    have h := costFree e.name
    unfold ScalarWrite at h
    constructor <;> intro eq <;> apply h <;> omega
  have targetSmall : (e.target.elim 0 y : ℤ).natAbs ≤ 2^B := by
    cases h : e.target with
    | none => simp [h]
    | some j => simpa [h] using small.1 j
  obtain ⟨t,k,bound,run,output⟩ := probe_correct R.scalar a B W u (y e.source) (e.target.elim 0 y) (c e.name)
    decode.safe_end wide forest.zero sourceHigh targetHigh readSrc readDst readCost targetAway costAway
    ⟨targetSmall,small.2 e.name⟩
  have ep : u.index (a+5) = epoch := (keep _ (.inl (by omega))).trans reading
  obtain ⟨after,ctl⟩ := new_forest e epoch forest (vertex_high layout) src dst name ep output
  refine ⟨t,12+k,by omega,decode.seq run,after,?_,?_,?_,?_⟩
  · rw [ctl _ (by omega),cursor]
    unfold b
    omega
  · exact (ctl _ (by omega)).trans ep
  · exact (ctl _ (by omega)).trans (keep _ (.inl (by omega)))
  · exact (ctl _ (by omega)).trans (keep _ (.inr (.inr rfl)))

private structure ScanInv {n D : ℕ} (R : Ports) (m : Mem) (enc : Fin D → ℕ)
    (xs : List (WireEdge n D)) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (seed : PointerForest n D) (epoch W outer : ℕ) (i : ℕ) (s : Mem) : Prop where
  safe : Safe W s
  forest : ForestOut R m s enc ((xs.take i).foldl (chooseEdge c y epoch) seed)
  position : s.index (R.scratch+7) = m.index R.edges + 6*i
  epochAt : s.index (R.scratch+5) = epoch
  outerAt : s.index (R.scratch+6) = outer
  count : s.index (R.scratch+8) = i

private theorem pass_step {n D B W : ℕ} (R : Ports) (m s : Mem) (xs : List (WireEdge n D))
    (costAddr enc : Fin D → ℕ) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (layout : DiscoverLayout R m n xs.length) (values : Values m y)
    (roster : RosterInput R m xs costAddr enc c) (safe : Safe W s) (wide : width B ≤ W)
    (valFree : ∀ i : Fin n, ¬ ScalarWrite R (m.index 74+i.val))
    (costFree : ∀ e, ¬ ScalarWrite R (costAddr e))
    (small : (∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (c e).natAbs ≤ 2^B)
    (f : PointerForest n D) (before : ForestOut R m s enc f) (epoch outer : ℕ)
    (reading : s.index (R.scratch+5) = epoch) (cursor : s.index (R.scratch+6) = outer) :
    ∃ t k, k ≤ 33*xs.length+4 ∧ Eval W (pass R) s k t ∧
      ForestOut R m t enc (xs.foldl (chooseEdge c y epoch) f) ∧
      t.index (R.scratch+5) = epoch+1 ∧ t.index (R.scratch+6) = outer := by
  let a := R.scratch
  let u := s.putIndex (a+7) (m.index R.edges)
  have edges : s.index R.edges = m.index R.edges := before.frame.idx _ layout.edgesFree
  have copy : Eval W (.op (.addrCopy (a+7) R.edges)) s 1 u := by
    have run := Block.Eval.op_addrCopy (safe := Safe W) s (a+7) R.edges safe safe
    simpa [u,edges] using run
  have uf := bump_forest before (l := vertex_high layout) (k := a+7) (x := m.index R.edges)
    (scratch_add R _ (by decide)) (by omega) (by omega) (by omega)
  let inv := ScanInv R m enc xs c y f epoch W outer
  have initial : inv 0 (u.putIndex (a+8) 0) := by
    have uf' := bump_forest uf (l := vertex_high layout) (k := a+8) (x := 0)
      (scratch_add R _ (by decide)) (by omega) (by omega) (by omega)
    refine ⟨safe,by simpa using uf',?_,?_,?_,?_⟩
    all_goals simp (disch := omega) [u,a,reading,cursor]
  obtain ⟨v,k,cost,run,done⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := edge R.scalar a) (a+8) R.edgeCount xs.length 30 inv u copy.safe_end initial (by
      intro i t h
      exact ⟨h.safe,h.count,(h.forest.frame.idx _ layout.countFree).trans roster.1⟩) (by
      intro i hi s h
      obtain ⟨t,k,cost,run,fo,pos,ep,j,cnt⟩ := edge_step R m s xs costAddr enc c y layout values roster
        h.safe wide valFree costFree small _ h.forest i epoch hi h.position h.epochAt
      let v := t.putIndex (a+8) (t.index (a+8)+1)
      have fo' := bump_forest fo (l := vertex_high layout) (k := a+8) (x := t.index (a+8)+1)
        (scratch_add R _ (by decide)) (by omega) (by omega) (by omega)
      refine ⟨t,k,cost,run,run.safe_end,?_,?_,?_,?_,?_⟩
      · simpa only [v,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil] using fo'
      all_goals simp (disch := omega) [v,a,pos,ep,j,cnt,h.outerAt,h.count])
  let t := v.putIndex (a+5) (v.index (a+5)+1)
  have step : Eval W (.op (.incr (a+5) (a+5))) v 1 t := Block.Eval.op_incr v _ _ done.safe done.safe
  have ht := bump_forest done.forest (l := vertex_high layout) (k := a+5) (x := v.index (a+5)+1)
    (scratch_add R _ (by decide)) (by omega) (by omega) (by omega)
  refine ⟨t,1+(k+1),by omega,copy.seq (run.seq step),by simpa [t] using ht,?_,?_⟩
  all_goals simp (disch := omega) [t,a,done.epochAt,done.outerAt]

private structure DiscoverInv {n D : ℕ} (R : Ports) (m : Mem) (enc : Fin D → ℕ)
    (xs : List (WireEdge n D)) (c : Fin D → ℤ) (y : Fin n → ℤ) (W i : ℕ) (s : Mem) : Prop where
  safe : Safe W s
  forest : ForestOut R m s enc (forestAfter xs c y i)
  epochAt : s.index (R.scratch+5) = i+2
  count : s.index (R.scratch+6) = i

theorem discover_correct {n D B W : ℕ} (R : Ports) (m : Mem) (xs : List (WireEdge n D))
    (costAddr enc : Fin D → ℕ) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (layout : DiscoverLayout R m n xs.length) (values : Values m y)
    (roster : RosterInput R m xs costAddr enc c) (safe : Safe W m) (wide : width B ≤ W)
    (valFree : ∀ i : Fin n, ¬ ScalarWrite R (m.index 74+i.val))
    (costFree : ∀ e, ¬ ScalarWrite R (costAddr e))
    (small : (∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (c e).natAbs ≤ 2^B) :
    ∃ t k, k ≤ 11+n*(7+(33*xs.length+7)) ∧ Eval W (discover R) m k t ∧
      ForestOut R m t enc (forestAfter xs c y n) := by
  obtain ⟨u,setup,entry⟩ := setup_correct R m n xs.length W layout safe (by unfold width at wide; omega)
  let a := R.scratch
  have seed : ForestOut R m u enc (forestAfter xs c y 0) := by
    refine ⟨entry.frame,entry.zero,entry.one,entry.terminal,entry.scalar,?_,?_⟩
    · intro i
      cases i with
      | none => exact entry.root
      | some i => exact entry.empty i
    · intro i k l h
      simp [forestAfter] at h
  let inv := DiscoverInv R m enc xs c y W
  have initial : inv 0 (u.putIndex (a+6) 0) := by
    have stay := bump_forest seed (l := vertex_high layout) (k := a+6) (x := 0)
      (scratch_add R _ (by decide)) (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
    refine ⟨setup.safe_end,stay,?_,?_⟩
    · simpa [a] using entry.epoch
    · simp [a]
  obtain ⟨t,k,cost,loop,done⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := pass R) (a+6) 76 n (33*xs.length+4) inv u setup.safe_end initial (by
      intro i s hs
      exact ⟨hs.safe,hs.count,(hs.forest.frame.idx _ layout.sizeFree).trans layout.dim⟩) (by
      intro i hi s hs
      obtain ⟨v,k,cost,run,res,episode,count⟩ := pass_step R m s xs costAddr enc c y
        layout values roster hs.safe wide valFree costFree small _ hs.forest (i+2) i hs.epochAt hs.count
      have fo := bump_forest res (l := vertex_high layout) (k := a+6) (x := v.index (a+6)+1)
        (scratch_add R _ (by decide)) (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
      refine ⟨v,k,cost,run,run.safe_end,?_,?_,?_⟩
      · simpa only [forestAfter] using fo
      · simp [a,episode]
      · simp [a,count])
  refine ⟨t,9+7*n+k,?_,setup.seq loop,done.forest⟩
  rw [show 11+n*(7+(33*xs.length+7)) = 9+7*n+(n*(33*xs.length+4+3)+2) by ring]
  exact Nat.add_le_add_left cost _

end EF1FPO.V5TightPathsRAM.Correct
