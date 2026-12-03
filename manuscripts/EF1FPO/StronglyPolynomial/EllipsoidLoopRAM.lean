import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess
import Mathlib.Data.Nat.Find
import OAI.Optimization.LinearProgramming.RAM.ArrayFill

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
namespace EF1FPO.V5EllipsoidLoopRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) (m : Mem) : Prop := ∀ i, ratBits (m.data i) ≤ W

structure Ports where
  iter : ℕ
  stop : ℕ
  zero : ℕ
  reply : ℕ
  quota : ℕ

structure Free (p : Ports) (I : Set ℕ) : Prop where
  iter_stop : p.iter ≠ p.stop
  iter_zero : p.iter ≠ p.zero
  stop_zero : p.stop ≠ p.zero
  quota_iter : p.quota ≠ p.iter
  reply_zero : p.reply ≠ p.zero
  outside : ∀ i ∈ I, i ≠ p.iter ∧ i ≠ p.stop ∧ i ≠ p.zero

structure Frame (S I : Set ℕ) (m t : Mem) : Prop where
  scalar : ∀ i ∈ S, t.data i = m.data i
  index : ∀ i ∈ I, t.index i = m.index i

structure Active (p : Ports) (N k : ℕ) (m : Mem) : Prop where
  iter : m.index p.iter = k
  stop : m.index p.stop = N
  zero : m.index p.zero = 0

def initialized (p : Ports) (m : Mem) : Mem :=
  ((m.putIndex p.iter 0).putIndex p.stop (m.index p.quota)).putIndex p.zero 0

def controlInit (p : Ports) : Fragment := .ofBlock (Block.straight
  [.addrConst p.iter 0, .addrCopy p.stop p.quota, .addrConst p.zero 0])

def haltBranch (p : Ports) : Fragment := .ofBlock (.op (.addrCopy p.stop p.iter))
def stepBranch (p : Ports) (step : Fragment) : Fragment :=
  .seq step (.ofBlock (.op (.incr p.iter p.iter)))
def pass (p : Ports) (trial step : Fragment) : Fragment :=
  .seq trial (.branch (.addrLT p.zero p.reply) (haltBranch p) (stepBranch p step))
def loop (p : Ports) (trial step : Fragment) : Fragment := .loop (.addrLT p.iter p.stop) (pass p trial step)
def search (p : Ports) (seed trial step : Fragment) : Fragment := .seq seed (.seq (controlInit p) (loop p trial step))

def Reply {D : ℕ} {α : Type*} (p : Ports) (Cut : ℕ → (Fin D → ℤ) → Mem → Prop)
    (Hit : α → Mem → Prop) (k : ℕ) (r : Sum α (Fin D → ℤ)) (m : Mem) : Prop :=
  match r with
  | .inl y => m.index p.reply = 1 ∧ Hit y (m.putIndex p.stop (m.index p.iter))
  | .inr a => m.index p.reply = 0 ∧ a ≠ 0 ∧ Cut k a m

structure Protocol {D : ℕ} {α : Type*} (p : Ports) (S I : Set ℕ) (N T U W : ℕ)
    (ask : ℕ → Sum α (Fin D → ℤ)) (Ready : ℕ → Mem → Prop)
    (Cut : ℕ → (Fin D → ℤ) → Mem → Prop) (Hit : α → Mem → Prop)
    (trial step : Fragment) : Prop where
  query : ∀ k < N, ∀ m, Active p N k m → Ready k m → Safe W m →
    ∃ t, trial.Run (fun q : ℚ => ratBits q ≤ W) m T t ∧ Active p N k t ∧
      Frame S I m t ∧ Reply p Cut Hit k (ask k) t
  advance : ∀ k < N, ∀ a m, ask k = .inr a → a ≠ 0 → Active p N k m → Cut k a m → Safe W m →
    ∃ t, step.Run (fun q : ℚ => ratBits q ≤ W) m U t ∧ Active p N k t ∧
      Frame S I m t ∧ Ready (k+1) (t.putIndex p.iter (k+1))

structure Outcome {D : ℕ} {α : Type*} (p : Ports) (S I : Set ℕ) (N : ℕ)
    (ask : ℕ → Sum α (Fin D → ℤ)) (Hit : α → Mem → Prop) (m t : Mem) : Prop where
  frame : Frame S I m t
  stop : (Cond.addrLT p.iter p.stop).test t = false
  firstHit : ∃ k < N, ∃ y, ask k = .inl y ∧ t.index p.iter = k ∧ Hit y t ∧
    ∀ i < k, ∃ a, ask i = .inr a


private theorem Frame.then_ {S I : Set ℕ} {m s t : Mem} (h : Frame S I m s) (g : Frame S I s t) :
    Frame S I m t := ⟨fun i hi => (g.scalar i hi).trans (h.scalar i hi),
      fun i hi => (g.index i hi).trans (h.index i hi)⟩

private theorem putIndex_frame {S I : Set ℕ} (m : Mem) (a v : ℕ) (h : ∀ i ∈ I, i ≠ a) :
    Frame S I m (m.putIndex a v) := ⟨fun _ _ => rfl, fun i hi => Memory.putIndex_ne _ (h i hi) _⟩

open Block.Eval

theorem controlInit_correct (p : Ports) (S I : Set ℕ) (N W : ℕ) (m : Mem)
    (hf : Free p I) (hm : Safe W m) (hn : m.index p.quota = N) :
    (controlInit p).Run (fun q : ℚ => ratBits q ≤ W) m 3 (initialized p m) ∧
      Active p N 0 (initialized p m) ∧ Frame S I m (initialized p m) := by
  let s := m.putIndex p.iter 0
  let t := s.putIndex p.stop (m.index p.quota)
  let u := t.putIndex p.zero 0
  have hquota : s.index p.quota = m.index p.quota := Memory.putIndex_ne _ hf.quota_iter _
  have hs : Safe W s := hm
  have ht : Safe W t := hs
  have hu : Safe W u := ht
  have r₁ := op_addrConst m p.iter 0 hm hs
  have r₂ : Block.Eval (Safe W) (.op (.addrCopy p.stop p.quota)) s 1 t := by
    simpa only [hquota] using op_addrCopy s p.stop p.quota hs
      (show Safe W (s.putIndex p.stop (s.index p.quota)) from hs)
  have r₃ := op_addrConst t p.zero 0 ht hu
  have hctl : Active p N 0 u := by
    refine ⟨?_, ?_, by simp [u]⟩
    · simp [u,t,s,hf.iter_stop,hf.iter_zero]
    · simp [u,t,hf.stop_zero,hn]
  exact ⟨Fragment.Run.ofBlock (r₁.seq (r₂.seq (r₃.seq (.skip hu)))), hctl,
    (putIndex_frame m p.iter 0 (fun i hi => (hf.outside i hi).1)).then_
      ((putIndex_frame s p.stop (m.index p.quota) (fun i hi => (hf.outside i hi).2.1)).then_
        (putIndex_frame t p.zero 0 (fun i hi => (hf.outside i hi).2.2)))⟩

set_option maxHeartbeats 600000 in
theorem loop_correct {D : ℕ} {α : Type*} (p : Ports) (S I : Set ℕ) (N T U W : ℕ)
    (ask : ℕ → Sum α (Fin D → ℤ)) (Ready : ℕ → Mem → Prop)
    (Cut : ℕ → (Fin D → ℤ) → Mem → Prop) (Hit : α → Mem → Prop)
    (trial step : Fragment) (hp : Protocol p S I N T U W ask Ready Cut Hit trial step)
    (hf : Free p I) (m : Mem) (hm : Safe W m) (ha : Active p N 0 m) (hr : Ready 0 m)
    (hh : ∃ k < N, ∃ y, ask k = .inl y) :
    ∃ t, (loop p trial step).Run (fun q : ℚ => ratBits q ≤ W) m (N*(T+U+5)+1) t ∧
      Outcome p S I N ask Hit m t := by
  classical
  let j := Nat.find hh
  have jSpec : j < N ∧ ∃ y, ask j = .inl y := Nat.find_spec hh
  obtain ⟨hj, y, hy⟩ := jSpec
  have earlier (k : ℕ) (hk : k < j) : ∃ a, ask k = .inr a := by
    cases hr : ask k with
    | inl z => exact (Nat.find_min hh hk ⟨hk.trans hj, z, hr⟩).elim
    | inr a => exact ⟨a, rfl⟩
  let P := fun q : ℚ => ratBits q ≤ W
  let C := T+U+5
  have go (l : ℕ) : ∀ k, k+l=j → ∀ s : Mem, Active p N k s → Ready k s → Safe W s →
      ∃ t, (loop p trial step).Run P s ((l+1)*C+1) t ∧ Frame S I s t ∧
        (Cond.addrLT p.iter p.stop).test t = false ∧ t.index p.iter = j ∧ Hit y t := by
    induction l with
    | zero =>
      intro k hk s hs hready hsafe
      have hkj : k=j := by omega
      subst k
      obtain ⟨u, rq, hu, hfr, hreply⟩ := hp.query j hj s hs hready hsafe
      obtain ⟨htag, hout⟩ : u.index p.reply = 1 ∧ Hit y (u.putIndex p.stop (u.index p.iter)) := by
        simpa only [hy,Reply] using hreply
      let t := u.putIndex p.stop (u.index p.iter)
      have hyes : (Cond.addrLT p.zero p.reply).test u = true := by simp [Cond.test,hu.zero,htag]
      have rhalt : (haltBranch p).Run P u 1 t :=
        Fragment.Run.ofBlock (op_addrCopy u p.stop p.iter rq.safe_end rq.safe_end)
      have hpass : (pass p trial step).Run P s (T+3) t := rq.seq (Fragment.Run.branchTrue hyes rhalt _)
      have startGuard : (Cond.addrLT p.iter p.stop).test s = true := by simp [Cond.test,hs.iter,hs.stop,hj]
      have haltGuard : (Cond.addrLT p.iter p.stop).test t = false := by simp [Cond.test,t,hf.iter_stop]
      have rloop := Fragment.Run.loopTrue startGuard hpass
        (Fragment.Run.loopFalse haltGuard rhalt.safe_end (pass p trial step))
      refine ⟨t, rloop.mono (by dsimp [C]; omega), hfr.then_ ?_, haltGuard,
        ?_, hout⟩
      · exact putIndex_frame u p.stop (u.index p.iter) (fun i hi => (hf.outside i hi).2.1)
      · simpa [t,hf.iter_stop] using hu.iter
    | succ l ih =>
      intro k hk s hs hready hsafe
      have hkj : k < j := by omega
      have hkN := hkj.trans hj
      obtain ⟨a, hcut⟩ := earlier k hkj
      obtain ⟨u, rq, hu, hfr, hreply⟩ := hp.query k hkN s hs hready hsafe
      obtain ⟨htag, hne, hcutready⟩ : u.index p.reply = 0 ∧ a ≠ 0 ∧ Cut k a u := by
        simpa only [hcut, Reply] using hreply
      obtain ⟨v, rstep, hv, hvf, hnext⟩ := hp.advance k hkN a u hcut hne hu hcutready rq.safe_end
      let z := v.putIndex p.iter (k+1)
      have rinc : (Fragment.ofBlock (.op (.incr p.iter p.iter))).Run P v 1 z := by
        have ri := op_incr (safe := Safe W) v p.iter p.iter rstep.safe_end rstep.safe_end
        have rr : (Fragment.ofBlock (.op (.incr p.iter p.iter))).Run P v 1
            (v.putIndex p.iter (v.index p.iter+1)) := Fragment.Run.ofBlock ri
        simpa only [hv.iter] using rr
      have rz : Active p N (k+1) z :=
        ⟨by simp [z],by simp [z,hf.iter_stop.symm,hv.stop],by simp [z,hf.iter_zero.symm,hv.zero]⟩
      have hno : (Cond.addrLT p.zero p.reply).test u = false := by simp [Cond.test,hu.zero,htag]
      have hpass : (pass p trial step).Run P s (T+(1+(U+1))) z :=
        rq.seq (Fragment.Run.branchFalse hno _ (rstep.seq rinc))
      have startGuard : (Cond.addrLT p.iter p.stop).test s = true := by simp [Cond.test,hs.iter,hs.stop,hkN]
      obtain ⟨t, rl, ht, hstop, hidx, hout⟩ := ih (k+1) (by omega) z rz hnext rinc.safe_end
      have rall := Fragment.Run.loopTrue startGuard hpass rl
      have hbound : 1+(T+(1+(U+1)))+1+((l+1)*C+1) ≤ (l+1+1)*C+1 := by
        rw [Nat.add_mul (l+1) 1 C, Nat.one_mul]
        dsimp [C]
        omega
      exact ⟨t, rall.mono hbound, hfr.then_ (hvf.then_ ((putIndex_frame v p.iter (k+1)
        (fun i hi => (hf.outside i hi).1)).then_ ht)), hstop, hidx, hout⟩
  obtain ⟨t, rr, hf', hs', hj', hy'⟩ := go j 0 (by simp) m ha hr hm
  exact ⟨t, rr.mono (Nat.add_le_add_right (Nat.mul_le_mul_right C (by omega)) 1),
    ⟨hf', hs', j, hj, y, hy, hj', hy', earlier⟩⟩

theorem search_correct {D : ℕ} {α : Type*} (p : Ports) (S I : Set ℕ) (N T U W B : ℕ)
    (ask : ℕ → Sum α (Fin D → ℤ)) (Ready : ℕ → Mem → Prop)
    (Cut : ℕ → (Fin D → ℤ) → Mem → Prop) (Hit : α → Mem → Prop)
    (seed trial step : Fragment) (hp : Protocol p S I N T U W ask Ready Cut Hit trial step)
    (hf : Free p I) (m : Mem)
    (hs : ∃ s, seed.Run (fun q : ℚ => ratBits q ≤ W) m B s ∧ Frame S I m s ∧
      s.index p.quota = N ∧ Ready 0 (initialized p s)) (hh : ∃ k < N, ∃ y, ask k = .inl y) :
    ∃ t, (search p seed trial step).Run (fun q : ℚ => ratBits q ≤ W) m (B+N*(T+U+5)+4) t ∧
      Outcome p S I N ask Hit m t := by
  obtain ⟨s, rs, hfs, hn, hs⟩ := hs
  obtain ⟨ri, hi, hfi⟩ := controlInit_correct p S I N W s hf rs.safe_end hn
  obtain ⟨t, rl, ht⟩ := loop_correct p S I N T U W ask Ready Cut Hit trial step hp hf _ ri.safe_end hi hs hh
  have rall := rs.seq (ri.seq rl)
  refine ⟨t, rall.mono ?_, ⟨hfs.then_ (hfi.then_ ht.frame), ht.stop, ht.firstHit⟩⟩
  omega

theorem search_fixedAccess (p : Ports) (seed trial step : Fragment)
    [seed.FixedAccess] [trial.FixedAccess] [step.FixedAccess] :
    (search p seed trial step).FixedAccess := by
  unfold search controlInit loop pass haltBranch stepBranch
  infer_instance

def diagBody : Block := .seq (.op (.store 21 13)) (.seq (seekBlock 21 21 23 0) (.op (.incr 21 21)))
def diag : Block := .seq (.op (.addrCopy 21 3)) (.forRange 22 0 diagBody)
def seedBlock : Block := .seq (Block.straight [.const 12 0,.const 13 1])
  (.seq (fillBlock 12 3 21 22 42) (.seq (fillBlock 12 6 21 22 0) diag))
def seed : Fragment := .ofBlock seedBlock

def seedCost (D : ℕ) : ℕ := 2+((5*(D*D)+3)+((5*D+3)+(D*(4*D+8)+3)))

private theorem diag_correct (D A W : ℕ) (m : Mem) (hm : Safe W m) (hA : 13 < A)
    (hd : m.index 0 = D) (ha : m.index 3 = A) :
    ∃ t, Block.Eval (Safe W) diag m (D*(4*D+8)+3) t ∧
      (∀ j < D, t.data (A+j*(D+1)) = m.data 13) ∧
      (∀ x, (∀ j < D, x ≠ A+j*(D+1)) → t.data x = m.data x) ∧
      (∀ i, i ≠ 21 → i ≠ 22 → i ≠ 23 → t.index i = m.index i) := by
  let I (i : ℕ) (t : Mem) := Safe W t ∧ t.index 22 = i ∧ t.index 21 = A+i*(D+1) ∧
    (∀ j, j ≠ 21 → j ≠ 22 → j ≠ 23 → t.index j = m.index j) ∧
    (∀ j < i, t.data (A+j*(D+1)) = m.data 13) ∧
    (∀ x, (∀ j < i, x ≠ A+j*(D+1)) → t.data x = m.data x)
  let s := m.putIndex 21 A
  have hstart : I 0 (s.putIndex 22 0) := by
    refine ⟨hm,by simp,by simp [s],?_,fun i hi => (Nat.not_lt_zero _ hi).elim,fun _ _ => rfl⟩
    intro i h₁ h₂ _
    simp [s,h₁,h₂]
  obtain ⟨t, rt, _, _, _, hif, ht, hf⟩ := forRange_invariant_exact (body := diagBody) 22 0 D
    (4*D+5) I s hm hstart (by
      intro i v hv
      exact ⟨hv.1,hv.2.1,(hv.2.2.2.1 0 (by decide) (by decide) (by decide)).trans hd⟩) (by
      intro i hi s ⟨hs,hi',hptr,hif,hw,hf⟩
      have hval : s.data 13 = m.data 13 := hf 13 (fun j _ => by omega)
      let u := s.putData (s.index 21) (s.data 13)
      have hu : Safe W u := by
        intro j
        by_cases h : j = s.index 21
        · simpa [u,h] using hs 13
        · rw [show u.data j = s.data j from Memory.putData_ne _ h _]
          exact hs j
      have rstore := op_store s 21 13 hs hu
      obtain ⟨v,rv,hvd,_,hvptr,hvf⟩ := seekBlock_correct (fun q : ℚ => ratBits q ≤ W) u 21 21 23 0 D
        (by decide) (by decide) (by decide) ((hif 0 (by decide) (by decide) (by decide)).trans hd) hu
      let w := v.putIndex 21 (v.index 21+1)
      have rw' := op_incr (safe := Safe W) v 21 21 rv.safe_end rv.safe_end
      have ri : Block.Eval (Safe W) diagBody s (4*D+5) w := by
        have hc : 1+((4*D+3)+1) = 4*D+5 := by omega
        rw [← hc]
        exact rstore.seq (rv.seq rw')
      refine ⟨w,ri,rv.safe_end,?_,?_,?_,?_,?_⟩
      · simp [w,hvf 22 (by decide) (by decide),u,hi']
      · simp only [w, Memory.putIndex_ne _ (show (21:ℕ) ≠ 22 by decide), Memory.putIndex_same]
        rw [hvptr, show u.index 21 = s.index 21 from rfl, hptr, Nat.add_mul]
        omega
      · intro j hj₁ hj₂ hj₃
        simp only [w,Memory.putIndex_ne _ hj₁,Memory.putIndex_ne _ hj₂,hvf j hj₃ hj₁]
        exact hif j hj₁ hj₂ hj₃
      · intro j hj
        change v.data (A+j*(D+1)) = m.data 13
        rw [hvd]
        by_cases he : j = i
        · subst j
          simpa [u,hptr] using hval
        · have hne : A+j*(D+1) ≠ s.index 21 := by
            rw [hptr]
            intro h
            apply he
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < D+1) (Nat.add_left_cancel h)
          rw [show u.data (A+j*(D+1)) = s.data (A+j*(D+1)) from Memory.putData_ne _ hne _]
          exact hw j (by omega)
      · intro x hx
        change v.data x = m.data x
        rw [hvd, show u.data x = s.data x from Memory.putData_ne _ (show x ≠ s.index 21 by rw [hptr]; exact hx i (by omega)) _]
        exact hf x (fun j hj => hx j (by omega)))
  have rcopy : Block.Eval (Safe W) (.op (.addrCopy 21 3)) m 1 s := by
    have h := op_addrCopy m 21 3 hm hm
    simpa only [ha] using h
  refine ⟨t, ?_, ht, hf, hif⟩
  have hcost : 1+(D*(4*D+5+3)+2) = D*(4*D+8)+3 := by
    rw [show 4*D+5+3 = 4*D+8 by omega]
    omega
  rw [← hcost]
  exact rcopy.seq rt

private theorem cell_lt {D A i j : ℕ} (hi : i < D) (hj : j < D) : A+i*D+j < A+D*D := by
  have hm := Nat.mul_le_mul_right D (show i+1 ≤ D by omega)
  rw [Nat.add_mul] at hm
  omega

private theorem div_cell {D i j : ℕ} (hj : j < D) : (i*D+j)/D = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right j i (by omega : 0 < D), Nat.div_eq_of_lt hj, zero_add]
theorem seed_correct (D A c W : ℕ) (m : Mem) (hm : Safe W m) (hw : 3 ≤ W) (hD : 0 < D)
    (hA : 13 < A) (hsep : A+D*D ≤ c)
    (hd : m.index 0 = D) (ha : m.index 3 = A) (hc : m.index 6 = c) (hsize : m.index 42 = D*D) :
    ∃ t, seed.Run (fun q : ℚ => ratBits q ≤ W) m (seedCost D) t ∧
      (∀ i j, i < D → j < D → t.data (A+i*D+j) = if i=j then 1 else 0) ∧
      (∀ i < D, t.data (c+i) = 0) ∧
      (∀ i, i ≠ 12 → i ≠ 13 → (i < A ∨ A+D*D ≤ i) → (i < c ∨ c+D ≤ i) → t.data i = m.data i) ∧
      (∀ i, i ≠ 21 → i ≠ 22 → i ≠ 23 → t.index i = m.index i) := by
  let P := fun q : ℚ => ratBits q ≤ W
  let s₁ := m.putData 12 0
  let s := s₁.putData 13 1
  have hp₀ : ratBits (0 : ℚ) ≤ W := (show ratBits (0 : ℚ) ≤ 3 by decide).trans hw
  have hp₁ : ratBits (1 : ℚ) ≤ W := (show ratBits (1 : ℚ) ≤ 3 by decide).trans hw
  have hs₁ : Safe W s₁ := by intro j; by_cases h : j=12 <;> simp [s₁,h,hp₀,hm j]
  have hs : Safe W s := by intro j; by_cases h : j=13 <;> simp [s,h,hp₁,hs₁ j]
  have rs : Block.Eval (Safe W) (Block.straight [.const 12 0,.const 13 1]) m 2 s :=
    (op_const m 12 0 hm hs₁).seq ((op_const s₁ 13 1 hs₁ hs).seq (.skip hs))
  have hsp : s.index 3 = A := ha
  obtain ⟨u,ru,hAdata,hAf,_,_,hAi⟩ := fillBlock_correct P s 12 3 21 22 42 (D*D)
    (by decide) (by decide) (by decide) hsize (by omega : 12 < s.index 3) hs
  have hd' : u.index 0 = D := (hAi 0 (by decide) (by decide)).trans hd
  have ha' : u.index 3 = A := (hAi 3 (by decide) (by decide)).trans ha
  have hc' : u.index 6 = c := (hAi 6 (by decide) (by decide)).trans hc
  obtain ⟨v,rv,hCdata,hCf,_,_,hCi⟩ := fillBlock_correct P u 12 6 21 22 0 D
    (by decide) (by decide) (by decide) hd' (by omega) ru.safe_end
  have hd'' : v.index 0 = D := (hCi 0 (by decide) (by decide)).trans hd'
  have ha'' : v.index 3 = A := (hCi 3 (by decide) (by decide)).trans ha'
  have hOne : v.data 13 = 1 := by
    rw [hCf 13 (Or.inl (by omega)), hAf 13 (Or.inl (by omega))]
    simp [s]
  have hZero : u.data 12 = 0 := by rw [hAf 12 (Or.inl (by omega))]; simp [s,s₁]
  obtain ⟨t,rt,hdiag,hdiagf,hdif⟩ := diag_correct D A W v rv.safe_end hA hd'' ha''
  have hOut (x : ℕ) (hx : x<A ∨ A+D*D≤x) : t.data x = v.data x :=
    hdiagf x (fun j hj he => by
      have ht : A+j*(D+1) < A+D*D := by
        rw [Nat.mul_succ]
        simpa only [Nat.add_assoc] using (cell_lt (A:=A) hj hj)
      omega)
  refine ⟨t, Fragment.Run.ofBlock (rs.seq (ru.seq (rv.seq rt))), ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    by_cases he : i=j
    · subst j
      simpa [Nat.mul_succ, hOne, Nat.add_assoc] using hdiag i hi
    · rw [ite_eq_right he]
      have hoff : ∀ k < D, A+i*D+j ≠ A+k*(D+1) := by
        intro k hk hh
        rw [Nat.mul_succ] at hh
        have he' : i*D+j = k*D+k := by omega
        have hiv : i=k := by
          have hd := congrArg (· / D) he'
          simpa only [div_cell hj, div_cell hk] using hd
        rw [hiv] at he'
        omega
      rw [hdiagf _ hoff, hCf _ (Or.inl (by rw [hc']; exact (cell_lt hi hj).trans_le hsep))]
      have hj' : i*D+j < D*D := by simpa using (cell_lt (A:=0) hi hj)
      have h := hAdata (i*D+j) hj'
      simpa [ha, s, s₁, Nat.add_assoc] using h
  · intro i hi
    rw [hOut _ (Or.inr (by omega))]
    simpa [hc',hZero] using hCdata i hi
  · intro i h₁ h₂ ha' hc'
    rw [hOut i ha', hCf i (by simpa [show u.index 6 = c from (hAi 6 (by decide) (by decide)).trans hc] using hc'),
      hAf i (by simpa [show s.index 3 = A from ha] using ha')]
    exact (Memory.putData_ne s₁ h₂ 1).trans (Memory.putData_ne m h₁ 0)
  · intro i h₁ h₂ h₃
    exact (hdif i h₁ h₂ h₃).trans ((hCi i h₂ h₁).trans (hAi i h₂ h₁))

theorem seed_fixedAccess : seed.FixedAccess := by
  unfold seed
  infer_instance

end EF1FPO.V5EllipsoidLoopRAM
