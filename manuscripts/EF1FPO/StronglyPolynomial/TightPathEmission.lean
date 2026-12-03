import EF1FPO.StronglyPolynomial.TightPathExtraction
import EF1FPO.StronglyPolynomial.TightPathNames
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! Fixed-address emission of the names on each path in the discovered forest. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Correct

open OAI.Optimization.LinearProgramming RAM RAM.Callable

private def outputWrite (R : Ports) (m : Mem) (n j : ℕ) : Prop := Scratch R j ∨ EmitCell R m n j

private abbrev IndexFrame (R : Ports) (m : Mem) (n : ℕ) (s t : Mem) :=
  ∀ j, ¬ outputWrite R m n j → t.index j = s.index j

private theorem notWritable {R : Ports} {m : Mem} {n j : ℕ} (h : ¬ DiscoverWrite R m n j)
    (e : ¬ EmitCell R m n j) : ¬ outputWrite R m n j :=
  fun b => b.elim (fun q => h (.inl q)) e

private theorem output_separation {R : Ports} {m : Mem} {n j : ℕ} (l : EmitLayout R m n)
    (h : EmitCell R m n j) : ¬ DiscoverWrite R m n j := by
  obtain ⟨b,i,h⟩ := h
  rcases h with rfl | ⟨lo,hi⟩
  · exact l.lengthFree b i
  · let k := j - (head R m b i.val+1)
    have hk : k < n := by dsimp [k]; omega
    have eq : head R m b i.val + 1 + (⟨k,hk⟩ : Fin n).val = j := by dsimp [k]; omega
    rw [← eq]
    exact l.nameFree b i ⟨k,hk⟩

private theorem rooted_range (R : Ports) (m : Mem) {n : ℕ} (a : Option (Fin n)) (k : ℕ) (hk : k<3) :
    ForestCell R m n (vertex R m a+k) := by
  cases a with
  | none => simp [ForestCell,vertex,row]; omega
  | some i => have hi := i.isLt; simp [ForestCell,vertex,row]; omega

private theorem frame_root (R : Ports) (m u t : Mem) {n E : ℕ} (layout : DiscoverLayout R m n E)
    (emitLayout : EmitLayout R m n) (frame : IndexFrame R m n u t) (a : Option (Fin n)) (k : ℕ) (hk : k<3) :
    t.index (vertex R m a+k) = u.index (vertex R m a+k) := by
  have hs : R.scratch+26 < vertex R m a := by
    have h := layout.rowsHigh
    cases a <;> simp [vertex,row] <;> omega
  apply frame
  intro p
  rcases p with q | q
  · unfold Scratch at q
    omega
  · exact output_separation emitLayout q (.inr (rooted_range R m a k hk))

private theorem frame_comp {R : Ports} {m u v t : Mem} {n : ℕ}
    (a : IndexFrame R m n u v) (b : IndexFrame R m n v t) : IndexFrame R m n u t :=
  fun j hj => (b j hj).trans (a j hj)

private theorem frame_scratch {R : Ports} {m u : Mem} {n k : ℕ} (hk : k ≤ 26) (v : ℕ) :
    IndexFrame R m n u (u.putIndex (R.scratch+k) v) := by
  intro j hj
  have ne : j ≠ R.scratch+k := fun e => hj (.inl (e.symm ▸ (show Scratch R (R.scratch+k) by unfold Scratch; omega)))
  exact Memory.putIndex_ne _ ne _

private theorem load_descriptors (R : Ports) (m u t : Mem) {n E : ℕ} (layout : DiscoverLayout R m n E)
    (e : EmitLayout R m n) (base : DiscoverFrame R m u n) (frame : IndexFrame R m n u t) :
    t.index 76 = n ∧ (∀ side, directory R t side = directory R m side) ∧
      (∀ side (i : Fin n), t.index (directory R m side+i.val) = header R m side i.val) ∧
      ∀ side (i : Fin n), t.index (header R m side i.val) = head R m side i.val := by
  have info (j : ℕ) (hf : ¬ DiscoverWrite R m n j) (he : ¬ EmitCell R m n j) : t.index j = m.index j :=
    (frame _ (notWritable hf he)).trans (base.idx _ hf)
  refine ⟨(info _ layout.sizeFree e.sizeFree).trans layout.dim,?_,?_,?_⟩
  · intro b
    cases b
    · exact info _ layout.leftFree e.leftFree
    · exact info _ layout.rightFree e.rightFree
  · intro side i
    exact info _ (e.directoryFree side i).1 (e.directoryFree side i).2
  · intro side i
    exact info _ (e.headPtrFree side i).1 (e.headPtrFree side i).2

private def nameOps (a : ℕ) : List Boot.AddressOp :=
  [.incr (a+15) (a+17), .load (a+17) (a+15), .incr (a+15) (a+15),
   .load (a+14) (a+15), .store (a+20) (a+14), .store (a+21) (a+14),
   .incr (a+20) (a+20), .incr (a+21) (a+21), .incr (a+24) (a+24)]

private def nameWrote (a left right j : ℕ) : Prop :=
  j = a+14 ∨ j = a+15 ∨ j = a+17 ∨ j = a+20 ∨ j = a+21 ∨ j = a+24 ∨ j = left ∨ j = right

private theorem name_eval (a W : ℕ) (s : Mem) (safe : Safe W s)
    (nodeHigh : a+26 < s.index (a+17)) (leftFree : ¬ (a ≤ s.index (a+20) ∧ s.index (a+20) ≤ a+26))
    (rightFree : ¬ (a ≤ s.index (a+21) ∧ s.index (a+21) ≤ a+26)) (apart : s.index (a+20) ≠ s.index (a+21)) :
    ∃ t, Eval W (emitName a) s 9 t ∧ t.data = s.data ∧
      t.index (a+17) = s.index (s.index (a+17)+1) ∧
      t.index (a+20) = s.index (a+20)+1 ∧ t.index (a+21) = s.index (a+21)+1 ∧
      t.index (a+24) = s.index (a+24)+1 ∧
      t.index (s.index (a+20)) = s.index (s.index (a+17)+2) ∧
      t.index (s.index (a+21)) = s.index (s.index (a+17)+2) ∧
      ∀ j, ¬ nameWrote a (s.index (a+20)) (s.index (a+21)) j → t.index j = s.index j := by
  let t := Boot.applyOps (nameOps a) s
  have run := Boot.ops_spec (fun q => ratBits q ≤ W) (nameOps a) s safe
  have hdata : t.data = s.data := Boot.ops_data _ _
  have apart' := apart.symm
  refine ⟨t,run,hdata,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp (disch := omega) [t,nameOps,Boot.applyOps,Boot.AddressOp.apply,apart,apart']
  intro j hj
  simp [nameWrote,not_or] at hj
  simp (disch := omega) [t,nameOps,Boot.applyOps,Boot.AddressOp.apply,hj]

private def nameSlot (R : Ports) (m : Mem) (b : Bool) (i j : ℕ) : ℕ := head R m b i+1+j
private def lengthSlot (R : Ports) (m : Mem) (b : Bool) (i : ℕ) : ℕ := header R m b i+1

private theorem name_uses_cell (R : Ports) (m : Mem) {n : ℕ} (b : Bool) (row j : Fin n) :
    EmitCell R m n (nameSlot R m b row.val j.val) := by
  have hj := j.isLt
  unfold nameSlot
  exact ⟨b,row,.inr ⟨by omega,by omega⟩⟩

private def walkWrite (R : Ports) (m : Mem) {n : ℕ} (i : Fin n) (j : ℕ) : Prop :=
  j ∈ [R.scratch+14,R.scratch+15,R.scratch+16,R.scratch+17,R.scratch+20,
    R.scratch+21,R.scratch+24,R.scratch+25] ∨ ∃ (b : Bool) (k : Fin n), j = nameSlot R m b i.val k.val

private theorem walk_to_output {R : Ports} {m : Mem} {n : ℕ} {i : Fin n} {j : ℕ}
    (hj : walkWrite R m i j) : outputWrite R m n j := by
  rcases hj with hs | ⟨b,k,rfl⟩
  · left
    unfold Scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact .inr (name_uses_cell R m b i k)

private theorem pointer_high {R : Ports} {m : Mem} {n E : ℕ}
    (layout : DiscoverLayout R m n E) (v : Option (Fin n)) : R.scratch+26 < vertex R m v := by
  have h := layout.rowsHigh
  cases v <;> simp [vertex,row] <;> omega

private theorem walk_ne {R : Ports} {m : Mem} {n : ℕ} {i : Fin n}
    (el : EmitLayout R m n) (j : ℕ) (lo : R.scratch ≤ j) (hi : j ≤ R.scratch+26)
    (away : j ∉ [R.scratch+14,R.scratch+15,R.scratch+16,R.scratch+17,R.scratch+20,
      R.scratch+21,R.scratch+24,R.scratch+25]) : ¬ walkWrite R m i j := by
  rintro (h | ⟨b,k,e⟩)
  · exact away h
  · apply el.nameFree b i k
    left
    subst j
    exact ⟨lo,hi⟩

private structure Walker {n D : ℕ} (R : Ports) (m start : Mem) (i : Fin n)
    (enc : Fin D → ℕ) (names : Option (Fin n) → List (Fin D)) (j : ℕ) (s : Mem) : Prop where
  data : s.data = start.data
  frame : ∀ r, ¬ walkWrite R m i r → s.index r = start.index r
  cursor : s.index (R.scratch+25) = j
  position : ∃ (seen : ℕ) (v : Option (Fin n)),
    s.index (R.scratch+24) = seen ∧ seen ≤ (names (some i)).length ∧
    s.index (R.scratch+17) = vertex R m v ∧
    s.index (R.scratch+20) = nameSlot R m false i.val seen ∧
    s.index (R.scratch+21) = nameSlot R m true i.val seen ∧
    (names (some i)).drop seen = names v ∧
    (seen = j ∨ names v = []) ∧
    ∀ b k, k < seen → ∀ hl : k < (names (some i)).length,
      s.index (nameSlot R m b i.val k) = enc ((names (some i))[k]'hl)

private theorem walker_step {n D E W : ℕ} (R : Ports) (m u start s : Mem) (i : Fin n)
    (enc : Fin D → ℕ) (names : Option (Fin n) → List (Fin D)) (f : PointerForest n D)
    (layout : DiscoverLayout R m n E) (el : EmitLayout R m n)
    (prev : IndexFrame R m n u start) (forest : ForestOut R m u enc f)
    (paths : LinkedNames f names) (len : (names (some i)).length ≤ n)
    (one : start.index (R.scratch+1) = 1) (safe : Safe W s)
    (j : ℕ) (loop : Walker R m start i enc names j s) :
    ∃ t k, k ≤ 12 ∧ Eval W (emitStep R.scratch) s k t ∧
      Walker R m start i enc names (j+1) (t.putIndex (R.scratch+25) (t.index (R.scratch+25)+1)) := by
  obtain ⟨seen,v,count,ble,atV,left,right,remain,active,out⟩ := loop.position
  let a := R.scratch
  let r := s.putIndex (a+16) (s.index (s.index (a+17)))
  have rd : Eval W (.op (.addrLoad (a+16) (a+17))) s 1 r := Block.Eval.op_addrLoad s _ _ safe safe
  have frame : IndexFrame R m n u s := frame_comp prev (fun k hk => loop.frame k (fun h => hk (walk_to_output h)))
  have originalRank : s.index (vertex R m v) = rank f v :=
    (by simpa using frame_root R m u s layout el frame v 0 (by decide) :
      s.index (vertex R m v) = u.index (vertex R m v)).trans (forest.ranks v)
  have rv : r.index (a+16) = rank f v := by simp [r,atV,originalRank,a]
  have oneS : s.index (a+1) = 1 := (loop.frame _ (walk_ne el _ (by omega) (by omega) (by simp [a]))).trans one
  have oneR : r.index (a+1) = 1 := by simp [r,a,oneS]
  have rkeep (q : ℕ) (ne : q ≠ a+16) : r.index q = s.index q := Memory.putIndex_ne _ ne _
  have fw (q : ℕ) (hn : ¬ walkWrite R m i q) : r.index q = s.index q :=
    rkeep q (fun he => hn (.inl (by simp [he,a])))
  have path := paths.describe v
  cases rest : names v with
  | nil =>
    simp only [rest] at path
    have tst : (Cond.addrLT (a+1) (a+16)).test r = false := by simp [Cond.test,oneR,rv,not_lt_of_ge path]
    let t := r.putIndex (a+25) (r.index (a+25)+1)
    have kept (q : ℕ) (n1 : q ≠ a+25) (n2 : q ≠ a+16) : t.index q = s.index q :=
      (Memory.putIndex_ne _ n1 _).trans (rkeep _ n2)
    have safeR : Safe W r := rd.safe_end
    refine ⟨r,2,by decide,rd.seq (.branchFalse tst (.skip safeR)),loop.data,?_,?_,?_⟩
    · intro q hh
      have h25 : q ≠ a+25 := fun he => hh (.inl (by simp [he,a]))
      exact (Memory.putIndex_ne _ h25 _).trans ((fw q hh).trans (loop.frame q hh))
    · simp [t,r,a,loop.cursor]
    · refine ⟨seen,v,?_,ble,?_,?_,?_,remain,.inr rest,?_⟩
      · exact (kept _ (by omega) (by omega)).trans count
      · exact (kept _ (by omega) (by omega)).trans atV
      · exact (kept _ (by omega) (by omega)).trans left
      · exact (kept _ (by omega) (by omega)).trans right
      · intro b k hk hl
        let q := nameSlot R m b i.val k
        have hkn : k<n := by omega
        have hh := el.nameFree b i ⟨k,hkn⟩
        have neq (d : ℕ) (hd : d≤26) : q ≠ a+d := fun eq => hh (.inl (show Scratch R q from eq.symm ▸ (show Scratch R (a+d) from ⟨by omega,by omega⟩)))
        exact (kept q (neq _ (by decide)) (neq _ (by decide))).trans (out b k hk hl)
  | cons x tail =>
    simp only [rest] at path
    obtain ⟨idx,k,l,atIdx,pointer,positive,rfl,eq⟩ := path
    have tst : (Cond.addrLT (a+1) (a+16)).test r = true := by
      simp [Cond.test,oneR,rv,atIdx,rank,pointer,positive]
    have seenLt : seen < (names (some i)).length := by
      by_contra! no
      simp [List.drop_eq_nil_of_le no,rest] at remain
    have act : seen = j := active.resolve_right (by simp [rest])
    let kSeen : Fin n := ⟨seen,by omega⟩
    have lp : r.index (a+20) = nameSlot R m false i.val seen := (rkeep _ (by omega)).trans left
    have rp : r.index (a+21) = nameSlot R m true i.val seen := (rkeep _ (by omega)).trans right
    have vr : r.index (a+17) = vertex R m v := (rkeep _ (by omega)).trans atV
    have nl : ¬ Scratch R (r.index (a+20)) := by rw [lp]; exact fun h => el.nameFree false i kSeen (.inl h)
    have nr : ¬ Scratch R (r.index (a+21)) := by rw [rp]; exact fun h => el.nameFree true i kSeen (.inl h)
    have ap : r.index (a+20) ≠ r.index (a+21) := by
      rw [lp,rp]
      intro e
      have bad := el.namesApart (a₁ := ((false,i),kSeen)) (a₂ := ((true,i),kSeen)) e
      cases bad
    obtain ⟨t,emitRun,dat,next,lp',rp',count',leftName,rightName,wrote⟩ := name_eval a W r rd.safe_end
      (vr.symm ▸ pointer_high layout v) nl nr ap
    have endFrame (q : ℕ) (hn : ¬ walkWrite R m i q) : t.index q = r.index q := by
      apply wrote q
      intro ht
      rcases ht with h | h | h | h | h | h | h | h
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inl (by simp [h,a]))
      · exact hn (.inr ⟨false,kSeen,h.trans lp⟩)
      · exact hn (.inr ⟨true,kSeen,h.trans rp⟩)
    have newData : t.data = start.data := dat.trans loop.data
    have prevParent := forest.parent idx k l pointer
    have oldParent : r.index (vertex R m v+1) = vertex R m l.target := by
      have keepR := rkeep (vertex R m v+1) (by have h := pointer_high layout v; omega)
      rw [keepR,frame_root R m u s layout el frame v 1 (by decide),atIdx]
      exact prevParent.1
    have oldName : r.index (vertex R m v+2) = enc l.cost := by
      have keepR := rkeep (vertex R m v+2) (by have h := pointer_high layout v; omega)
      rw [keepR,frame_root R m u s layout el frame v 2 (by decide),atIdx]
      exact prevParent.2
    have rc : r.index (a+24) = seen := (rkeep _ (by omega)).trans count
    have idx25 : t.index (a+25) = s.index (a+25) := by
      have hScratch : Scratch R (a+25) := ⟨by omega,by omega⟩
      have excludeL : a+25 ≠ r.index (a+20) := fun h => nl (h ▸ hScratch)
      have excludeR : a+25 ≠ r.index (a+21) := fun h => nr (h ▸ hScratch)
      exact (wrote _ (by simp [nameWrote,excludeL,excludeR])).trans (rkeep _ (by omega))
    let z := t.putIndex (a+25) (t.index (a+25)+1)
    refine ⟨t,12,le_rfl,rd.seq (.branchTrue tst emitRun),newData,?_,?_,?_⟩
    · intro q hn
      have h25 : q ≠ a+25 := fun h => hn (.inl (by simp [h,a]))
      exact (Memory.putIndex_ne _ h25 _).trans ((endFrame q hn).trans ((fw q hn).trans (loop.frame q hn)))
    · simp [z,a,idx25,loop.cursor]
    · refine ⟨seen+1,l.target,?_,by omega,?_,?_,?_,?_,.inl (by omega),?_⟩
      · simp [z,a,count',rc]
      · simp [z,a,next,vr,oldParent]
      · simp [z,a,lp',lp,nameSlot,Nat.add_assoc]
      · simp [z,a,rp',rp,nameSlot,Nat.add_assoc]
      · have h := List.drop_eq_getElem_cons seenLt
        rw [remain,rest] at h
        exact (List.cons.inj h).2.symm.trans eq
      · intro b d hd hl
        have dn : d<n := by omega
        let q := nameSlot R m b i.val d
        have hn := el.nameFree b i ⟨d,dn⟩
        have qScratch (shift : ℕ) (bound : shift≤26) : q ≠ a+shift :=
          fun e => hn (.inl (show Scratch R q from e.symm ▸ (show Scratch R (a+shift) from ⟨by omega,by omega⟩)))
        rw [show z.index q = t.index q from Memory.putIndex_ne _ (qScratch 25 (by decide)) _]
        by_cases now : d = seen
        · subst d
          have h := List.drop_eq_getElem_cons seenLt
          rw [remain,rest] at h
          have value := (List.cons.inj h).1
          rw [← value]
          cases b
          · simpa [q,lp,vr,oldName] using leftName
          · simpa [q,rp,vr,oldName] using rightName
        · have hOld : d < seen := by omega
          have off (side : Bool) : q ≠ nameSlot R m side i.val seen := by
            intro e
            have same := el.namesApart (a₁ := ((b,i),(⟨d,dn⟩ : Fin n))) (a₂ := ((side,i),kSeen)) e
            exact now (congrArg (fun v : (Bool × Fin n) × Fin n => v.2.val) same)
          have old := wrote q (by
            simp [nameWrote,lp,rp,qScratch 14 (by decide),qScratch 15 (by decide),qScratch 17 (by decide),
              qScratch 20 (by decide),qScratch 21 (by decide),qScratch 24 (by decide),off false,off true])
          exact old.trans ((rkeep _ (qScratch 16 (by decide))).trans (out b d hOld hl))

private def rowInitOps (a : ℕ) : List Boot.AddressOp :=
  [.copy (a+17) (a+3), .load (a+22) (a+18), .load (a+20) (a+22),
   .incr (a+22) (a+22), .incr (a+20) (a+20), .load (a+23) (a+19),
   .load (a+21) (a+23), .incr (a+23) (a+23), .incr (a+21) (a+21), .set (a+24) 0]

private def rowInitPort (a j : ℕ) : Prop :=
  j = a+17 ∨ j = a+20 ∨ j = a+21 ∨ j = a+22 ∨ j = a+23 ∨ j = a+24

private theorem rowInit_frame (a : ℕ) (s : Mem) (j : ℕ) (h : ¬ rowInitPort a j) :
    (Boot.applyOps (rowInitOps a) s).index j = s.index j := by
  simp only [rowInitPort,not_or] at h
  simp (disch := omega) [rowInitOps,Boot.applyOps,Boot.AddressOp.apply,h]

private theorem rowInit_scratch {a j : ℕ} (h : rowInitPort a j) : a ≤ j ∧ j ≤ a+26 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private def rowEndOps (a : ℕ) : List Boot.AddressOp :=
  [.store (a+22) (a+24), .store (a+23) (a+24), .incr (a+18) (a+18),
   .incr (a+19) (a+19), .incr (a+3) (a+3), .incr (a+3) (a+3), .incr (a+3) (a+3)]

private def rowEndPort (a x y j : ℕ) : Prop :=
  j = a+3 ∨ j = a+18 ∨ j = a+19 ∨ j = x ∨ j = y

private theorem rowEnd_frame (a : ℕ) (s : Mem) (j : ℕ)
    (separate : a+23 ≠ s.index (a+22))
    (h : ¬ rowEndPort a (s.index (a+22)) (s.index (a+23)) j) :
    (Boot.applyOps (rowEndOps a) s).index j = s.index j := by
  simp only [rowEndPort,not_or] at h
  simp (disch := omega) [rowEndOps,Boot.applyOps,Boot.AddressOp.apply,separate,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

private def rowData {n D : ℕ} (R : Ports) (m : Mem) (enc : Fin D → ℕ)
    (names : Option (Fin n) → List (Fin D)) (i : Fin n) (s : Mem) : Prop :=
  ∀ b, s.index (lengthSlot R m b i.val) = (names (some i)).length ∧
    ∀ k (hk : k < (names (some i)).length),
      s.index (nameSlot R m b i.val k) = enc ((names (some i))[k]'hk)

private def rowWrite {n : ℕ} (R : Ports) (m : Mem) (i : Fin n) (j : ℕ) : Prop :=
  Scratch R j ∨ ∃ b, j = lengthSlot R m b i.val ∨ ∃ k : Fin n, j = nameSlot R m b i.val k.val

private theorem row_to_output {R : Ports} {m : Mem} {n : ℕ} {i : Fin n} {j : ℕ}
    (hj : rowWrite R m i j) : outputWrite R m n j := by
  rcases hj with hs | ⟨b,rfl | ⟨k,rfl⟩⟩
  · exact .inl hs
  · exact .inr ⟨b,i,.inl rfl⟩
  · exact .inr (name_uses_cell R m b i k)

private theorem name_not_scratch {R : Ports} {m : Mem} {n : ℕ} (el : EmitLayout R m n)
    (b : Bool) (i k : Fin n) : ¬ Scratch R (nameSlot R m b i.val k.val) :=
  fun s => el.nameFree b i k (.inl s)

private theorem length_not_scratch {R : Ports} {m : Mem} {n : ℕ} (el : EmitLayout R m n)
    (b : Bool) (i : Fin n) : ¬ Scratch R (lengthSlot R m b i.val) :=
  fun s => el.lengthFree b i (.inl s)

private theorem row_write_rel {R : Ports} {m : Mem} {n : ℕ} {i : Fin n} {j : ℕ}
    (hj : walkWrite R m i j) : rowWrite R m i j := by
  rcases hj with hs | ⟨b,k,rfl⟩
  · refine .inl ?_
    unfold Scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact .inr ⟨b,.inr ⟨k,rfl⟩⟩

private theorem walkRow {n D E W : ℕ} (R : Ports) (m u s : Mem) (i : Fin n)
    (enc : Fin D → ℕ) (names : Option (Fin n) → List (Fin D)) (f : PointerForest n D)
    (layout : DiscoverLayout R m n E) (el : EmitLayout R m n)
    (frame : IndexFrame R m n u s) (forest : ForestOut R m u enc f)
    (paths : LinkedNames f names) (len : (names (some i)).length ≤ n)
    (one : s.index (R.scratch+1) = 1) (safe : Safe W s)
    (node : s.index (R.scratch+3) = vertex R m (some i))
    (ld : s.index (R.scratch+18) = directory R m false+i.val)
    (rd : s.index (R.scratch+19) = directory R m true+i.val) :
    ∃ t k, k ≤ 15*n+19 ∧ Eval W (emitRow R.scratch) s k t ∧
      t.data = s.data ∧ rowData R m enc names i t ∧
      (∀ j, ¬ rowWrite R m i j → t.index j = s.index j) ∧
      t.index (R.scratch+3) = vertex R m (some i)+3 ∧
      t.index (R.scratch+18) = directory R m false+i.val+1 ∧
      t.index (R.scratch+19) = directory R m true+i.val+1 ∧
      t.index (R.scratch+1) = s.index (R.scratch+1) ∧
      t.index (R.scratch+26) = s.index (R.scratch+26) := by
  let a := R.scratch
  let u0 := Boot.applyOps (rowInitOps a) s
  have boot : Eval W (Boot.program (rowInitOps a)) s 10 u0 :=
    Boot.ops_spec (fun q => ratBits q ≤ W) _ _ safe
  obtain ⟨_,_,hdr,headEq⟩ := load_descriptors R m u s layout el forest.frame frame
  have idx0 := rowInit_frame a s
  have u0frame : IndexFrame R m n u u0 := frame_comp frame
    (fun q h => idx0 q (fun he => h (.inl (rowInit_scratch he))))
  have u0one : u0.index (a+1) = 1 :=
    (idx0 _ (by simp [rowInitPort])).trans one
  have u0node : u0.index (a+17) = vertex R m (some i) := by
    simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,node,a]
  have exclude (q : ℕ) (j : ℕ) (hj : j≤26) (h : ¬ DiscoverWrite R m n q) :
      q ≠ a+j := fun e => h (.inl (e.symm ▸ (show Scratch R (a+j) from ⟨by omega,by omega⟩)))
  have dirL (j : ℕ) (hj : j≤26) := exclude _ j hj (el.directoryFree false i).1
  have dirR (j : ℕ) (hj : j≤26) := exclude _ j hj (el.directoryFree true i).1
  have headL (j : ℕ) (hj : j≤26) := exclude _ j hj (el.headPtrFree false i).1
  have headR (j : ℕ) (hj : j≤26) := exclude _ j hj (el.headPtrFree true i).1
  have dirL17 := dirL 17 (by decide)
  have dirR17 := dirR 17 (by decide)
  have dirR20 := dirR 20 (by decide)
  have dirR22 := dirR 22 (by decide)
  have headL17 := headL 17 (by decide)
  have headL22 := headL 22 (by decide)
  have headR17 := headR 17 (by decide)
  have headR20 := headR 20 (by decide)
  have headR22 := headR 22 (by decide)
  have headR23 := headR 23 (by decide)
  have ldA : s.index (a+18) = directory R m false+i.val := ld
  have rdA : s.index (a+19) = directory R m true+i.val := rd
  have u0lenL : u0.index (a+22) = lengthSlot R m false i.val := by
    simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,ldA,hdr,lengthSlot,dirL17]
  have u0lenR : u0.index (a+23) = lengthSlot R m true i.val := by
    simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,rdA,hdr,lengthSlot,
      dirR17,dirR20,dirR22]
  have u0left : u0.index (a+20) = nameSlot R m false i.val 0 := by
    simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,ldA,hdr,headEq,nameSlot,
      dirL17,headL17,headL22]
  have u0right : u0.index (a+21) = nameSlot R m true i.val 0 := by
    simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,rdA,hdr,headEq,nameSlot,
      dirR17,dirR20,dirR22,
      headR17,headR20,headR22,headR23]
  let I := Walker R m u0 i enc names
  have init : I 0 (u0.putIndex (a+25) 0) := by
    refine ⟨rfl,?_,by simp [a],0,some i,?_,Nat.zero_le _,?_,?_,?_,rfl,.inl rfl,?_⟩
    · intro q h
      exact Memory.putIndex_ne _ (fun he => h (.inl (by simp [he,a]))) _
    · simp (disch := omega) [u0,rowInitOps,Boot.applyOps,Boot.AddressOp.apply,a]
    · simp (disch := omega) [a,u0node]
    · simp (disch := omega) [a,u0left]
    · simp (disch := omega) [a,u0right]
    · intro b k hk
      omega
  obtain ⟨w,l,cost,loop,done⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := emitStep a) (a+25) 76 n 12 I u0 boot.safe_end init (by
      intro j t ht
      have ff : IndexFrame R m n u t := frame_comp u0frame
        (fun q h => ht.frame q (fun he => h (walk_to_output he)))
      exact ⟨fun q => (congrArg (fun x : ℚ => ratBits x) (congrFun ht.data q)).trans_le (boot.safe_end q),ht.cursor,(load_descriptors R m u t layout el forest.frame ff).1⟩)
    (by
      intro j _ t ht
      have hs : Safe W t := fun q => (congrArg (fun x : ℚ => ratBits x) (congrFun ht.data q)).trans_le (boot.safe_end q)
      exact walker_step R m u u0 t i enc names f layout el u0frame forest paths len u0one hs j ht)
  obtain ⟨seen,v,count,ble,_,_,_,remain,active,out⟩ := done.position
  have countDone : seen = (names (some i)).length := by
    rcases active with h | h
    · omega
    · have e := congrArg List.length remain
      simp [h] at e
      omega
  have wds (j : ℕ) (lo : a≤j) (hi : j≤a+26)
      (apart : j ∉ [a+14,a+15,a+16,a+17,a+20,a+21,a+24,a+25]) :
      w.index j = u0.index j := done.frame j (walk_ne el j lo hi apart)
  have hw22 : w.index (a+22) = lengthSlot R m false i.val :=
    (wds _ (by omega) (by omega) (by simp)).trans u0lenL
  have hw23 : w.index (a+23) = lengthSlot R m true i.val :=
    (wds _ (by omega) (by omega) (by simp)).trans u0lenR
  have wld : w.index (a+18) = directory R m false+i.val :=
    (wds _ (by omega) (by omega) (by simp)).trans ((idx0 _ (by simp [rowInitPort])).trans ld)
  have wrd : w.index (a+19) = directory R m true+i.val :=
    (wds _ (by omega) (by omega) (by simp)).trans ((idx0 _ (by simp [rowInitPort])).trans rd)
  have wnode : w.index (a+3) = vertex R m (some i) :=
    (wds _ (by omega) (by omega) (by simp)).trans ((idx0 _ (by simp [rowInitPort])).trans node)
  have apart : w.index (a+22) ≠ w.index (a+23) := by
    rw [hw22,hw23]
    intro e
    have h := el.lengthsApart (a₁ := (false,i)) (a₂ := (true,i)) e
    cases h
  have freeL : ¬ Scratch R (w.index (a+22)) := hw22.symm ▸ length_not_scratch el false i
  have freeR : ¬ Scratch R (w.index (a+23)) := hw23.symm ▸ length_not_scratch el true i
  have neL (j : ℕ) (hj : j≤26) : a+j ≠ w.index (a+22) :=
    fun h => freeL (h ▸ (show Scratch R (a+j) from ⟨by omega,by omega⟩))
  have neR (j : ℕ) (hj : j≤26) : a+j ≠ w.index (a+23) :=
    fun h => freeR (h ▸ (show Scratch R (a+j) from ⟨by omega,by omega⟩))
  have neL3 := neL 3 (by decide)
  have neL18 := neL 18 (by decide)
  have neL19 := neL 19 (by decide)
  have neL23 := neL 23 (by decide)
  have neL24 := neL 24 (by decide)
  have neR3 := neR 3 (by decide)
  have neR18 := neR 18 (by decide)
  have neR19 := neR 19 (by decide)
  have neL1 := neL 1 (by decide)
  have neR1 := neR 1 (by decide)
  have neL26 := neL 26 (by decide)
  have neR26 := neR 26 (by decide)
  have lengthApart := apart.symm
  let t := Boot.applyOps (rowEndOps a) w
  have endRun : Eval W (Boot.program (rowEndOps a)) w 7 t :=
    Boot.ops_spec (fun q => ratBits q ≤ W) _ _ loop.safe_end
  have exec : Eval W (emitRow R.scratch) s (10+(l+7)) t := boot.seq (loop.seq endRun)
  refine ⟨t,10+(l+7),by omega,exec,(Boot.ops_data _ _).trans (done.data.trans (Boot.ops_data _ _)),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro b
    constructor
    · have same : t.index (w.index (a+22)) = w.index (a+24) ∧
          t.index (w.index (a+23)) = w.index (a+24) := by
        constructor <;>
          simp (disch := omega) [t,rowEndOps,Boot.applyOps,Boot.AddressOp.apply,apart,lengthApart,
            neL3,neL18,neL19,neL23,neL24,
            neR3,neR18,neR19,neL3.symm,neL18.symm,neL19.symm,neR3.symm,neR18.symm,neR19.symm]
      cases b
      · rw [← hw22]; exact same.1.trans (count.trans countDone)
      · rw [← hw23]; exact same.2.trans (count.trans countDone)
    · intro k hk
      let p := nameSlot R m b i.val k
      let j : Fin n := ⟨k,by omega⟩
      have hFree := name_not_scratch el b i j
      have notAt (d : ℕ) (hd : d≤26) : p ≠ a+d := fun e =>
        hFree (show Scratch R p from e.symm ▸ (show Scratch R (a+d) from ⟨by omega,by omega⟩))
      have hPL : p ≠ w.index (a+22) := fun e => el.crossApart false b i i j (hw22.symm.trans e.symm)
      have hPR : p ≠ w.index (a+23) := fun e => el.crossApart true b i i j (hw23.symm.trans e.symm)
      exact (rowEnd_frame a w p (neL23) (by simp [rowEndPort,notAt 3 (by decide),notAt 18 (by decide),
        notAt 19 (by decide),hPL,hPR])).trans (out b k (by omega) hk)
  · intro q h
    have fw : ¬ rowEndPort a (w.index (a+22)) (w.index (a+23)) q := by
      intro e
      rcases e with rfl | rfl | rfl | e | e
      · exact h (.inl ⟨by omega,by omega⟩)
      · exact h (.inl ⟨by omega,by omega⟩)
      · exact h (.inl ⟨by omega,by omega⟩)
      · exact h (.inr ⟨false,.inl (e.trans hw22)⟩)
      · exact h (.inr ⟨true,.inl (e.trans hw23)⟩)
    exact (rowEnd_frame a w q (neL23) fw).trans ((done.frame q (fun e => h (row_write_rel e))).trans
      (idx0 q (fun e => h (.inl (rowInit_scratch e)))))
  · change t.index (a+3) = _
    simp (disch := omega) [t,rowEndOps,Boot.applyOps,Boot.AddressOp.apply,wnode,
      neL3,neL23,neR3]
  · change t.index (a+18) = _
    simp (disch := omega) [t,rowEndOps,Boot.applyOps,Boot.AddressOp.apply,wld,
      neL18,neL23,neR18]
  · change t.index (a+19) = _
    simp (disch := omega) [t,rowEndOps,Boot.applyOps,Boot.AddressOp.apply,wrd,
      neL19,neL23,neR19]
  · exact (rowEnd_frame a w (a+1) (neL23) (by simp [rowEndPort,neL1,neR1])).trans
      ((wds _ (by omega) (by omega) (by simp)).trans (idx0 _ (by simp [rowInitPort])))
  · exact (rowEnd_frame a w (a+26) (neL23) (by simp [rowEndPort,neL26,neR26])).trans
      ((wds _ (by omega) (by omega) (by simp)).trans (idx0 _ (by simp [rowInitPort])))


private def emitInitOps (R : Ports) : List Boot.AddressOp :=
  let a := R.scratch
  [.copy (a+18) R.left,.copy (a+19) R.right,.copy (a+3) (a+2),
    .incr (a+3) (a+3),.incr (a+3) (a+3),.incr (a+3) (a+3)]

private structure EmitInv {n D : ℕ} (R : Ports) (m u : Mem) (enc : Fin D → ℕ)
    (names : Option (Fin n) → List (Fin D)) (j : ℕ) (s : Mem) : Prop where
  data : s.data = u.data
  frame : IndexFrame R m n u s
  cursor : s.index (R.scratch+26) = j
  rowPointer : s.index (R.scratch+3) = row R m (j+1)
  left : s.index (R.scratch+18) = directory R m false+j
  right : s.index (R.scratch+19) = directory R m true+j
  one : s.index (R.scratch+1) = 1
  done : ∀ i : Fin n, i.val < j → rowData R m enc names i s

private theorem rowWrite_other_length {R : Ports} {m : Mem} {n : ℕ} (el : EmitLayout R m n)
    {i j : Fin n} (different : j ≠ i) (b : Bool) : ¬ rowWrite R m i (lengthSlot R m b j.val) := by
  rintro (h | ⟨b', h | ⟨k,h⟩⟩)
  · exact length_not_scratch el b j h
  · exact different (congrArg Prod.snd (el.lengthsApart (a₁ := (b,j)) (a₂ := (b',i)) h))
  · exact el.crossApart b b' j i k h

private theorem rowWrite_other_name {R : Ports} {m : Mem} {n : ℕ} (el : EmitLayout R m n)
    {i j : Fin n} (different : j ≠ i) (b : Bool) (k : Fin n) :
    ¬ rowWrite R m i (nameSlot R m b j.val k.val) := by
  rintro (h | ⟨b', h | ⟨l,h⟩⟩)
  · exact name_not_scratch el b j k h
  · exact el.crossApart b' b i j k h.symm
  · exact different (congrArg (fun x : (Bool × Fin n) × Fin n => x.1.2)
      (el.namesApart (a₁ := ((b,j),k)) (a₂ := ((b',i),l)) h))

theorem emit_correct {n D E W : ℕ} (R : Ports) (m u : Mem) (enc : Fin D → ℕ)
    (f : PointerForest n D) (names : Option (Fin n) → List (Fin D))
    (layout : DiscoverLayout R m n E) (el : EmitLayout R m n)
    (forest : ForestOut R m u enc f) (paths : LinkedNames f names)
    (length : ∀ i : Fin n, (names (some i)).length ≤ n) (safe : Safe W u) :
    ∃ t k, k ≤ 8+n*(15*n+22) ∧ Eval W (emit R) u k t ∧
      Framed R m t ∧ NamesAt R m t enc (fun i => names (some i)) := by
  let a := R.scratch
  let u0 := Boot.applyOps (emitInitOps R) u
  have boot : Eval W (Boot.program (emitInitOps R)) u 6 u0 := Boot.ops_spec (fun q => ratBits q ≤ W) _ _ safe
  have initPres (j : ℕ) (h3 : j ≠ a+3) (h18 : j ≠ a+18) (h19 : j ≠ a+19) :
      u0.index j = u.index j := by
    simp [u0,emitInitOps,Boot.applyOps,Boot.AddressOp.apply,a,h3,h18,h19]
  have dirL : u.index R.left = m.index R.left := forest.frame.idx _ layout.leftFree
  have dirR : u.index R.right = m.index R.right := forest.frame.idx _ layout.rightFree
  have r18 : R.right ≠ a+18 := fun e =>
    layout.rightFree (.inl (e.symm ▸ (show Scratch R (a+18) from ⟨by omega,by omega⟩)))
  let I := EmitInv R m u enc names
  have init : I 0 (u0.putIndex (a+26) 0) := by
    refine ⟨Boot.ops_data _ _,?_,by simp [a],?_,?_,?_,?_,?_⟩
    · intro j h
      have ne (d : ℕ) (hd : d≤26) : j ≠ a+d := fun e =>
        h (.inl (e.symm ▸ (show Scratch R (a+d) from ⟨by omega,by omega⟩)))
      exact (Memory.putIndex_ne _ (ne 26 (by decide)) _).trans
        (initPres _ (ne 3 (by decide)) (ne 18 (by decide)) (ne 19 (by decide)))
    · simp (disch := omega) [u0,emitInitOps,Boot.applyOps,Boot.AddressOp.apply,a,forest.terminal,row]
    · simp (disch := omega) [u0,emitInitOps,Boot.applyOps,Boot.AddressOp.apply,a,dirL,directory]
    · simp (disch := omega) [u0,emitInitOps,Boot.applyOps,Boot.AddressOp.apply,a,dirR,directory,r18]
    · exact (Memory.putIndex_ne _ (by omega) _).trans ((initPres _ (by omega) (by omega) (by omega)).trans forest.one)
    · intro i hi
      omega
  obtain ⟨t,k,cost,run,done⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := emitRow a) (a+26) 76 n (15*n+19) I u0 boot.safe_end init (by
      intro j s h
      exact ⟨fun q => (congrArg (fun x : ℚ => ratBits x) (congrFun h.data q)).trans_le (safe q),h.cursor,(load_descriptors R m u s layout el forest.frame h.frame).1⟩) (by
      intro j hj s h
      let i : Fin n := ⟨j,hj⟩
      have hs : Safe W s := fun q => (congrArg (fun x : ℚ => ratBits x) (congrFun h.data q)).trans_le (safe q)
      obtain ⟨v,l,hL,exec,data,rowResult,keep,node,ld,rd,one,count⟩ := walkRow R m u s i enc names f
        layout el h.frame forest paths (length i) h.one hs h.rowPointer h.left h.right
      let z := v.putIndex (a+26) (v.index (a+26)+1)
      have counter : v.index (a+26) = j := count.trans h.cursor
      refine ⟨v,l,hL,exec,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact data.trans h.data
      · exact frame_comp (frame_comp h.frame (fun q nh => keep q (fun he => nh (row_to_output he))))
          (frame_scratch (R := R) (k := 26) (by decide) _)
      · simp [a,counter]
      · have q := Memory.putIndex_ne v (show a+3 ≠ a+26 by omega) (v.index (a+26)+1)
        exact q.trans (node.trans (by simp [vertex,row,i]; omega))
      · simp [a,ld,i,Nat.add_assoc]
      · simp [a,rd,i,Nat.add_assoc]
      · exact (Memory.putIndex_ne _ (show a+1 ≠ a+26 by omega) _).trans (one.trans h.one)
      · intro b hb side
        by_cases equal : b = i
        · subst b
          have r := rowResult side
          refine ⟨?_,?_⟩
          · have no := length_not_scratch el side i
            have apart : lengthSlot R m side i.val ≠ a+26 := fun he =>
              no (he.symm ▸ (show Scratch R (a+26) from ⟨by omega,by omega⟩))
            exact (Memory.putIndex_ne _ apart _).trans r.1
          · intro q hq
            let d : Fin n := ⟨q,by have := length i; omega⟩
            have no := name_not_scratch el side i d
            have apart : nameSlot R m side i.val q ≠ a+26 := fun he =>
              no (he.symm ▸ (show Scratch R (a+26) from ⟨by omega,by omega⟩))
            exact (Memory.putIndex_ne _ apart _).trans (r.2 _ hq)
        · have earlier : b.val < j := by
            have ne : b.val ≠ j := fun e => equal (Fin.ext e)
            omega
          have r := h.done b earlier side
          refine ⟨?_,?_⟩
          · have no := length_not_scratch el side b
            have apart : lengthSlot R m side b.val ≠ a+26 := fun he =>
              no (he.symm ▸ (show Scratch R (a+26) from ⟨by omega,by omega⟩))
            exact (Memory.putIndex_ne _ apart _).trans ((keep _ (rowWrite_other_length el equal _)).trans r.1)
          · intro q hq
            let d : Fin n := ⟨q,by have := length b; omega⟩
            have no := name_not_scratch el side b d
            have apart : nameSlot R m side b.val q ≠ a+26 := fun he =>
              no (he.symm ▸ (show Scratch R (a+26) from ⟨by omega,by omega⟩))
            exact (Memory.putIndex_ne _ apart _).trans
              ((keep _ (rowWrite_other_name el equal side d)).trans (r.2 _ hq)))
  change k ≤ n*(15*n+22)+2 at cost
  refine ⟨t,6+k,by omega,boot.seq run,?_,length,?_⟩
  · constructor
    · intro j hj
      have d : ¬ DiscoverWrite R m n j := by
        intro h
        rcases h with h | h
        · exact hj (.inl h)
        · exact hj (.inr (.inl (by simpa [ForestCell,layout.dim] using h)))
      have hcell : ¬ EmitCell R m n j := by
        intro he
        apply hj
        exact .inr (.inr (show EmitCell R m (m.index 76) j by rwa [layout.dim]))
      exact (done.frame j (notWritable d hcell)).trans (forest.frame.idx _ d)
    · intro j hj
      exact (congrFun done.data j).trans (forest.frame.val _ hj)
  · obtain ⟨_,dirs,headers,heads⟩ := load_descriptors R m u t layout el forest.frame done.frame
    intro b i
    have r := done.done i i.isLt b
    refine ⟨dirs b,?_,?_,r.1,r.2⟩
    · simp only [header,dirs]
      exact headers b i
    · have hed : header R t b i.val = header R m b i.val := by
        simp only [header,dirs]
        exact headers b i
      simp only [head,hed]
      exact heads b i

theorem fragment_correct {n D B W : ℕ} (R : Ports) (m : Mem) (xs : List (WireEdge n D))
    (costAddr enc : Fin D → ℕ) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (G : V5Trial.System (Fin n) (Fin D)) (_cover : V5TightPaths.Covers (pureRoster xs) G)
    (_greatest : G.Greatest (fun e => (c e : ℝ)) (fun i => (y i : ℝ)))
    (ld : DiscoverLayout R m n xs.length) (le : EmitLayout R m n)
    (values : Values m y) (roster : RosterInput R m xs costAddr enc c)
    (safe : Safe W m) (wide : width B ≤ W)
    (valFree : ∀ i : Fin n, ¬ ScalarWrite R (m.index 74+i.val))
    (costFree : ∀ e, ¬ ScalarWrite R (costAddr e))
    (small : (∀ i, (y i).natAbs ≤ 2^B) ∧ ∀ e, (c e).natAbs ≤ 2^B) :
    ∃ t, (fragment R).Run (fun q : ℚ => ratBits q ≤ W) m (clock n xs.length) t ∧
      Framed R m t ∧ NamesAt R m t enc (V5TightPaths.names (pureRoster xs) c y) := by
  obtain ⟨u,k,kl,run,forest⟩ := discover_correct R m xs costAddr enc c y ld values roster safe wide valFree costFree small
  let names := fun a : Option (Fin n) => a.elim [] (V5TightPaths.names (pureRoster xs) c y)
  have lp : LinkedNames (forestAfter xs c y n) names := links_correct xs c y
  obtain ⟨t,l,ll,em,frame,out⟩ := emit_correct R m u enc _ names ld le forest lp
    (fun i => V5TightPaths.names_length (pureRoster xs) c y i) run.safe_end
  refine ⟨t,(Fragment.Run.ofBlock (run.seq em)).mono ?_,frame,out⟩
  unfold clock
  calc
    k+l ≤ (11+n*(7+(33*xs.length+7)))+(8+n*(15*n+22)) := Nat.add_le_add kl ll
    _ = 19+n*(7+(xs.length*33+7)+(15*n+22)) := by ring

end EF1FPO.V5TightPathsRAM.Correct
