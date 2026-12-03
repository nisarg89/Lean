import EF1FPO.StronglyPolynomial.CeilingStep
import EF1FPO.StronglyPolynomial.EliminateDeletion
import EF1FPO.StronglyPolynomial.MaskRAM

/-! Native retained-mask control with an explicit per-mask callback. -/

set_option autoImplicit false

namespace EF1FPO.V5CeilingLoopRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate

abbrev Mem := Memory ℚ

/-- The callback may use the forest ABI in registers 0–23. The caller chooses
control ports compatible with its scratch layout; the mask base stays at 11. -/
structure Ports where
  stop : ℕ
  flag : ℕ
  target : ℕ
  zero : ℕ
  weight : ℕ → ℕ

structure StaticPorts (a : Ports) (A : Set ℕ) : Prop where
  distinct : a.stop ≠ a.flag
  stop_base : a.stop ≠ 11
  flag_base : a.flag ≠ 11
  stop_free : a.stop ∉ A
  flag_free : a.flag ∉ A

def guard (a : Ports) : Cond := .addrLT a.stop a.flag

def initialized (a : Ports) (m : Mem) : Mem := (m.putIndex a.stop 0).putIndex a.flag 1

def init (a : Ports) : Fragment := .ofBlock (.seq (.op (.addrConst a.stop 0)) (.op (.addrConst a.flag 1)))

def dispatch (a : Ports) : Fragment :=
  .branch (guard a) (V5MaskRAM.eraseFragment a.target a.zero) (.ofBlock .skip)

def body (a : Ports) (f : Fragment) : Fragment := .seq f (dispatch a)

def loop (a : Ports) (f : Fragment) : Fragment := .loop (guard a) (body a f)

def fragment (a : Ports) (f : Fragment) : Fragment := .seq (init a) (loop a f)

/-- Each pass pays for the callback, at most three dispatch steps, a guard
and a back jump. The failed guard after the terminal pass costs one. -/
def loopCost (C d : ℕ) : ℕ := (d + 1) * (C + 5) + 1

def cost (C d : ℕ) : ℕ := 2 + loopCost C d

structure Frame (D A : Set ℕ) (m t : Mem) : Prop where
  data : ∀ j ∈ D, t.data j = m.data j
  index : ∀ j ∈ A, t.index j = m.index j

def TableFree (J : Instance) (a : Ports) (D : Set ℕ) (m : Mem) : Prop :=
  ∀ p, V5MaskRAM.cell J m p ∉ D ∧ V5MaskRAM.cell J m p ≠ a.zero

structure Active (J : Instance) (a : Ports) (D : Set ℕ) (R : Mask J → Mem → Prop)
    (s : Mask J) (m : Mem) : Prop where
  rep : V5MaskRAM.Rep J s m
  free : TableFree J a D m
  anchor : m.index a.stop = 0
  zero : m.data a.zero = 0
  running : (guard a).test m = true
  ready : R s m

structure PassPost (J : Instance) (a : Ports) (D A : Set ℕ) (R : Mask J → Mem → Prop)
    (s : Mask J) (m t : Mem) (r : (J.Agent → ℚ) ⊕ Pair J) : Prop where
  rep : V5MaskRAM.Rep J s t
  base : t.index 11 = m.index 11
  anchor : t.index a.stop = 0
  zero : t.data a.zero = 0
  frame : Frame D A m t
  result : match r with
    | .inl q => (guard a).test t = false ∧ ∀ i, t.data (a.weight i.val) = q i
    | .inr p => (guard a).test t = true ∧ t.index a.target = V5MaskRAM.cell J t p ∧ R s t

variable {I : Instance} {mode : Bool}

structure PassSpec (P : Preparation I mode) (a : Ports) (D A : Set ℕ)
    (R : Mask P.prepared → Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (step : Step P.prepared) (f : Fragment) : Prop where
  run : ∀ s w m, Invariant P s w → Active P.prepared a D R s m → m.AllData safe →
    ∃ t, f.Run safe m C t ∧ PassPost P.prepared a D A R s m t (step s)
  eraseReady : ∀ s p m, p ∈ s → R s m →
    R (s.erase p) (m.putData (V5MaskRAM.cell P.prepared m p) 0)

structure Finished (J : Instance) (a : Ports) (D A : Set ℕ) (m t : Mem) (r : Result J) : Prop where
  rep : V5MaskRAM.Rep J r.remaining t
  base : t.index 11 = m.index 11
  frame : Frame D A m t
  stopped : (guard a).test t = false
  weights : ∀ i, t.data (a.weight i.val) = r.weights i

instance fragment_fixedAccess (a : Ports) (f : Fragment) [f.FixedAccess] :
    (fragment a f).FixedAccess := by
  unfold fragment init loop body dispatch
  infer_instance

private theorem Frame.then_frame {D A : Set ℕ} {m t u : Mem}
    (h : Frame D A m t) (h' : Frame D A t u) : Frame D A m u :=
  ⟨fun j hj => (h'.data j hj).trans (h.data j hj),
    fun j hj => (h'.index j hj).trans (h.index j hj)⟩

theorem loop_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (a : Ports) (D A : Set ℕ) (R : Mask P.prepared → Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (step : Step P.prepared) (f : Fragment) (spec : PassSpec P a D A R safe C step f)
    (hd : DeletionSound P.prepared) (hs : StepSound P step)
    (fuel : ℕ) (s : Mask P.prepared) (w : I.Weights) (m : Mem)
    (h : Invariant P s w) (hm : Active P.prepared a D R s m) (safe_m : m.AllData safe)
    (bound : s.card ≤ fuel) :
    ∃ r t, run P.prepared step fuel s = some r ∧
      (loop a f).Run safe m (loopCost C r.deletions) t ∧ Finished P.prepared a D A m t r := by
  have terminal (fuel : ℕ) (s : Mask P.prepared) (m : Mem) (q : P.prepared.Agent → ℚ)
      (h : Invariant P s w) (hm : Active P.prepared a D R s m) (safe_m : m.AllData safe)
      (hq : step s = .inl q) :
      ∃ r t, run P.prepared step fuel s = some r ∧
        (loop a f).Run safe m (loopCost C r.deletions) t ∧ Finished P.prepared a D A m t r := by
    obtain ⟨t, ht, post⟩ := spec.run s w m h hm safe_m
    have result := post.result
    rw [hq] at result
    obtain ⟨stopped, weights⟩ := result
    have hskip : (Fragment.ofBlock .skip).Run safe t 0 t :=
      Fragment.Run.ofBlock (.skip ht.safe_end)
    have stepRun := ht.seq (Fragment.Run.branchFalse stopped
      (V5MaskRAM.eraseFragment a.target a.zero) hskip)
    have haltRun := Fragment.Run.loopFalse stopped ht.safe_end (body a f)
    have exec := Fragment.Run.loopTrue hm.running stepRun haltRun
    refine ⟨⟨q, s, 0⟩, t, by simp [V5Eliminate.run, hq], ?_,
      ⟨post.rep, post.base, post.frame, stopped, weights⟩⟩
    exact exec.mono (by simp [loopCost]; omega)
  induction fuel generalizing s m with
  | zero =>
    cases he : step s with
    | inl q => exact terminal 0 s m q h hm safe_m he
    | inr p =>
      have hp := hs s w h
      rw [he] at hp
      have hpos := Finset.card_pos.mpr ⟨p, hp.1⟩
      omega
  | succ k ih =>
    cases he : step s with
    | inl q => exact terminal (k + 1) s m q h hm safe_m he
    | inr p =>
      have hp := hs s w h
      rw [he] at hp
      obtain ⟨t, ht, post⟩ := spec.run s w m h hm safe_m
      have result := post.result
      rw [he] at result
      obtain ⟨running, target, ready⟩ := result
      let u := t.putData (V5MaskRAM.cell P.prepared t p) 0
      obtain ⟨_, erase, erased⟩ := V5MaskRAM.erase_correct p a.target a.zero safe ht.safe_end
        post.rep h.live hp.1 target post.zero
      have hbase : u.index 11 = m.index 11 := (congrFun erased.indices 11).trans post.base
      have hfree (q : Pair P.prepared) : V5MaskRAM.cell P.prepared t q ∉ D ∧
          V5MaskRAM.cell P.prepared t q ≠ a.zero := by
        simpa only [V5MaskRAM.cell, post.base] using hm.free q
      have active : Active P.prepared a D R (s.erase p) u := by
        refine ⟨erased.rep, ?_, (congrFun erased.indices a.stop).trans post.anchor,
          (erased.dataFrame a.zero (hfree p).2.symm).trans post.zero, ?_,
          spec.eraseReady s p t hp.1 ready⟩
        · intro q
          simpa only [V5MaskRAM.cell, hbase] using hm.free q
        · change decide (u.index a.stop < u.index a.flag) = true
          rw [show u.index = t.index from erased.indices]
          exact running
      have hframe : Frame D A t u :=
        ⟨fun j hj => erased.dataFrame j (fun eq => (hfree p).1 (eq ▸ hj)),
          fun j _ => congrFun erased.indices j⟩
      have hcard := Finset.card_erase_add_one hp.1
      obtain ⟨r, out, href, hrun, done⟩ := ih (s.erase p) u
        (invariant_erase P hP hd h p hp.2) active erase.safe_end (by omega)
      refine ⟨{ r with deletions := r.deletions + 1 }, out,
        by simp [V5Eliminate.run, he, href], ?_,
        ⟨done.rep, done.base.trans hbase, (post.frame.then_frame hframe).then_frame done.frame,
          done.stopped, done.weights⟩⟩
      have stepRun := ht.seq (Fragment.Run.branchTrue running erase (Fragment.ofBlock .skip))
      exact (Fragment.Run.loopTrue hm.running stepRun hrun).mono (by
        simp only [loopCost, Nat.add_mul, Nat.one_mul]
        omega)

theorem outer_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (a : Ports) (D A : Set ℕ) (R : Mask P.prepared → Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (step : Step P.prepared) (f : Fragment) (spec : PassSpec P a D A R safe C step f)
    (hd : DeletionSound P.prepared) (hs : StepSound P step) (m : Mem) (ok : StaticPorts a A)
    (safe_m : m.AllData safe) (rep : V5MaskRAM.Rep P.prepared (initial P.prepared) m)
    (free : TableFree P.prepared a D m) (zero : m.data a.zero = 0)
    (ready : R (initial P.prepared) (initialized a m)) :
    ∃ r t, eliminate P step = some r ∧
      (fragment a f).Run safe m (cost C (P.prepared.n * P.prepared.m)) t ∧
      Finished P.prepared a D A m t r ∧ r.deletions ≤ P.prepared.n * P.prepared.m ∧
      Invariant P r.remaining (fun i => (r.weights i : ℝ)) := by
  let s := initial P.prepared
  let start := initialized a m
  have hbase : start.index 11 = m.index 11 := by
    simp [start, initialized, ok.stop_base.symm, ok.flag_base.symm]
  have hframe : Frame D A m start := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro j hj
    have hStop : j ≠ a.stop := fun eq => ok.stop_free (eq ▸ hj)
    have hFlag : j ≠ a.flag := fun eq => ok.flag_free (eq ▸ hj)
    simp [start, initialized, hStop, hFlag]
  have active : Active P.prepared a D R s start := by
    refine ⟨?_, ?_, ?_, zero, ?_, ready⟩
    · intro p
      change m.data (V5MaskRAM.cell P.prepared start p) = (working P.prepared s).v p.1 p.2
      simpa only [V5MaskRAM.cell, hbase] using rep p
    · intro p
      simpa only [V5MaskRAM.cell, hbase] using free p
    · simp [start, initialized, ok.distinct]
    · simp [guard, Cond.test, start, initialized, ok.distinct]
  have hInit : (init a).Run safe m 2 start :=
    Fragment.Run.ofBlock
      ((Block.Eval.op_addrConst (safe := Memory.AllData safe) m a.stop 0 safe_m safe_m).seq
        (Block.Eval.op_addrConst (m.putIndex a.stop 0) a.flag 1 safe_m safe_m))
  have hcap : P.prepared.Positive P.prepared.cap := fun _ => by norm_num [Instance.cap]
  obtain ⟨w, hw, _, _⟩ := P.prepared.greatest_weights P.prepared.cap hcap (P.prepared_cap_covers hP)
  obtain ⟨r, out, href, hr, done⟩ := loop_correct P hP a D A R safe C step f spec hd hs
    s.card s w start (invariant_initial P hP hw) active hInit.safe_end le_rfl
  have href' : eliminate P step = some r := href
  obtain ⟨r', hr', _, hdim, hinv⟩ := eliminate_correct P hP hd step hs
  have same : r' = r := Option.some.inj (hr'.symm.trans href')
  subst r'
  have hcost : loopCost C r.deletions ≤ loopCost C (P.prepared.n * P.prepared.m) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdim 1)) 1
  exact ⟨r, out, href', hInit.seq (hr.mono hcost),
    ⟨done.rep, done.base.trans hbase, hframe.then_frame done.frame, done.stopped, done.weights⟩,
    hdim, hinv⟩

theorem ceiling_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (a : Ports) (D A : Set ℕ) (R : Mask P.prepared → Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (f : Fragment) (spec : PassSpec P a D A R safe C (V5CeilingStep.step P.prepared endpoints grid) f)
    (m : Mem) (ok : StaticPorts a A) (safe_m : m.AllData safe)
    (rep : V5MaskRAM.Rep P.prepared (initial P.prepared) m)
    (free : TableFree P.prepared a D m) (zero : m.data a.zero = 0)
    (ready : R (initial P.prepared) (initialized a m)) :
    ∃ r t, eliminate P (V5CeilingStep.step P.prepared endpoints grid) = some r ∧
      (fragment a f).Run safe m (cost C (P.prepared.n * P.prepared.m)) t ∧
      Finished P.prepared a D A m t r ∧ r.deletions ≤ P.prepared.n * P.prepared.m ∧
      Invariant P r.remaining (fun i => (r.weights i : ℝ)) := by
  exact outer_correct P hP a D A R safe C _ f spec (V5Eliminate.deletionSound P.prepared)
    (V5CeilingStep.step_sound P hP endpoints grid he hg) m ok safe_m rep free zero ready

end EF1FPO.V5CeilingLoopRAM
