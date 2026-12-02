import FairDivision.Cake.Protocol.Calls
import FairDivision.Cake.Geometry.MeasureIntervals

/-! Finite adaptive composition of observed calls. A physical same-point evaluation replaces
an intermediate local return command, providing a paid handoff even on null tapes. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

namespace FairDivision.Cake.FiniteCalls

open MeasureTheory Set
open scoped ENNReal

variable {S : Type*} {n : ℕ} [MeasurableSpace S]

abbrev Cost := ℝ≥0∞

def AtStartLegal (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) : Prop :=
  ∀ seed t H T d, p.runFrom profile policy seed (.running h tr 0) t = .running H T d →
    match p.next H with
    | .inl (.inl q) => q.2.1 ≤ q.2.2
    | .inl (.inr q) => q.Feasible profile
    | .inr _ => True

def AmongReturns (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) (good : History n → Division n → Prop) : Prop :=
  ∀ seed t H A q, p.runFrom profile policy seed (.running h tr 0) t = .returned H A q → good H A

def Terminates (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) : Prop :=
  ∀ᵐ seed ∂seedLaw, ∃ t H A q, p.runFrom profile policy seed (.running h tr 0) t = .returned H A q

def MeanCharge (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) : Cost :=
  ∫⁻ seed, (⨆ t, Calls.PrefixCharge p profile policy seed (.running h tr 0) t) ∂seedLaw

def CertifiedAt (gap : ℕ) (p : Protocol n) (profile : Profile n) (policy : CutPolicy n) (h : History n)
    (tr : QueryHistory n) (B : Cost) (good : History n → Division n → Prop) : Prop :=
  AtStartLegal p profile policy h tr ∧ AmongReturns p profile policy h tr good ∧
    Terminates p profile policy h tr ∧ MeanCharge p profile policy h tr ≤ B ∧
    Calls.StartProgress p profile policy h tr gap

/-- The gap-four specialization used by the weighted splitters and Combine. -/
def Certified (p : Protocol n) (profile : Profile n) (policy : CutPolicy n) (h : History n)
    (tr : QueryHistory n) (B : Cost) (good : History n → Division n → Prop) : Prop :=
  CertifiedAt 4 p profile policy h tr B good

structure Program (S : Type*) (n : ℕ) [MeasurableSpace S] where
  child : S × History n → Protocol n
  child_measurable : Calls.MeasurableFamily child
  done : S → Unit ⊕ Division n
  done_measurable : Measurable done
  handoff : S × History n × Division n → S
  handoff_measurable : Measurable handoff
  handoffAgent : Agent n

/-- The actual padding event and its companion public query event. -/
def padding (i : Agent n) : EvalQuery n × ℝ := ((i,0,0),0)

private abbrev ProgressState (S : Type*) (n : ℕ) := History n ⊕ (S × History n)
private abbrev State (S : Type*) (n : ℕ) := (S × History n) × ProgressState S n

private def emptyDivision (n : ℕ) : Division n := ⟨0,Fin.elim0⟩

private def terminal (n : ℕ) (out : Unit ⊕ Division n) : Step n :=
  .inr (.inr (out.elim (fun _ => emptyDivision n) id))

private theorem measurable_terminal (n : ℕ) : Measurable (terminal n) :=
  measurable_inr.comp (measurable_inr.comp (measurable_const.sumElim measurable_id))

private def substituteReturn (agent : Agent n) : Step n → Step n
  | .inl q => .inl q
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr _) => .inl (.inl (agent,0,0))

private theorem measurable_substituteReturn (agent : Agent n) : Measurable (substituteReturn agent) :=
  measurable_inl.sumElim (measurable_const.sumElim measurable_const)

private def receiveAction (p : Program S n) (s : S) (h : History n) (e : Event n) :
    Step n → ProgressState S n
  | .inr (.inr D) => .inr (p.handoff (s,h,D),h.push e)
  | _ => .inl (h.push e)

private theorem measurable_receiveAction (p : Program S n) :
    Measurable (fun z : (S × History n × Event n) × Step n =>
      receiveAction p z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (Replay.measurable_historyPush.comp measurable_fst.snd)
  · apply Replay.measurable_prod_sum
    · exact measurable_inl.comp (Replay.measurable_historyPush.comp measurable_fst.snd)
    · exact measurable_inr.comp ((p.handoff_measurable.comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).prodMk
          (Replay.measurable_historyPush.comp measurable_fst.snd))

private def receive (p : Program S n) (z : State S n × Event n) : State S n :=
  let (input,phase) := z.1
  let e := z.2
  match phase with
  | .inl h => (input, receiveAction p input.1 h e ((p.child input).next h))
  | .inr arg => (input,.inr arg)

private theorem measurable_receive (p : Program S n) : Measurable (receive p) := by
  let F : ((S × History n) × Event n) × ProgressState S n → State S n :=
    fun z => receive p ((z.1.1,z.2),z.1.2)
  suffices h : Measurable F by
    exact h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  apply Replay.measurable_prod_sum
  · let Y := ((S × History n) × Event n) × History n
    have select : Measurable (fun z : Y => (p.child z.1.1).next z.2) :=
      p.child_measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have action := (measurable_receiveAction p).comp
      ((measurable_fst.fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)).prodMk select)
    exact measurable_fst.fst.prodMk action
  · exact measurable_fst.fst.prodMk (measurable_inr.comp measurable_snd)

private def start (s : S) (h : History n) : State S n := ((s,h),.inl h)

private def observed (p : Program S n) (s : S) (entry h : History n) : State S n :=
  Calls.scan (receive p) entry.1 (start s entry) h

private theorem measurable_observed (p : Program S n) :
    Measurable (fun z : (S × History n) × History n => observed p z.1.1 z.1.2 z.2) := by
  have hLen : Measurable (fun h : History n => h.1) := by
    apply Measurable.of_comap_le
    apply le_iInf
    intro m
    apply MeasurableSpace.comap_le_iff_le_map.2
    exact (show Measurable (fun _ : Fin m → Event n => m) from measurable_const)
  have hs : Measurable (fun z : (S × History n) × History n => start z.1.1 z.1.2) :=
    measurable_fst.prodMk (measurable_inl.comp measurable_fst.snd)
  exact (Calls.measurable_scan (receive p) (measurable_receive p)).comp
    (((hLen.comp measurable_fst.snd).prodMk hs).prodMk measurable_snd)

private theorem observed_push (p : Program S n) (s : S) (entry h : History n) (e : Event n)
    (hlen : entry.1 ≤ h.1) :
    observed p s entry (h.push e) = receive p (observed p s entry h,e) :=
  Calls.scan_push _ _ _ _ _ hlen

private def selectNext (p : Program S n) (continuation : (S × History n) × History n → Step n)
    (z : State S n × History n) : Step n :=
  match z.1.2 with
  | .inl h => substituteReturn p.handoffAgent ((p.child z.1.1).next h)
  | .inr arg => continuation (arg,z.2)

private theorem measurable_selectNext (p : Program S n)
    (c : (S × History n) × History n → Step n) (hc : Measurable c) : Measurable (selectNext p c) := by
  let F : ((S × History n) × History n) × ProgressState S n → Step n :=
    fun z => selectNext p c ((z.1.1,z.2),z.1.2)
  suffices h : Measurable F by
    exact h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  apply Replay.measurable_prod_sum
  · exact (measurable_substituteReturn p.handoffAgent).comp
      (p.child_measurable.comp (measurable_fst.fst.prodMk measurable_snd))
  · exact hc.comp (measurable_snd.prodMk measurable_fst.snd)

private def nextFuel (p : Program S n) : (k : ℕ) → (S × History n) × History n → Step n
  | 0, z => terminal n (p.done z.1.1)
  | k+1, z => (p.done z.1.1).elim
    (fun _ => selectNext p (nextFuel p k) (observed p z.1.1 z.1.2 z.2,z.2))
    (fun out => .inr (.inr out))

private theorem measurable_nextFuel (p : Program S n) (k : ℕ) : Measurable (nextFuel p k) := by
  induction k with
  | zero => exact (measurable_terminal n).comp (p.done_measurable.comp measurable_fst.fst)
  | succ k ih =>
    let X := (S × History n) × History n
    let a : X × (Unit ⊕ Division n) → Step n := fun z => z.2.elim
      (fun _ => selectNext p (nextFuel p k) (observed p z.1.1.1 z.1.1.2 z.1.2,z.1.2))
      (fun out => .inr (.inr out))
    suffices hm : Measurable a by
      exact hm.comp (measurable_id.prodMk (p.done_measurable.comp measurable_fst.fst))
    apply Replay.measurable_prod_sum
    · exact (measurable_selectNext p _ ih).comp
        (((measurable_observed p).comp measurable_fst).prodMk measurable_fst.snd)
    · exact measurable_inr.comp (measurable_inr.comp measurable_snd)

private def implementation (p : Program S n) (z : (ℕ × S) × History n) : Protocol n where
  next h := nextFuel p z.1.1 ((z.1.2,z.2),h)
  measurable_next := (measurable_nextFuel p _).comp (measurable_const.prodMk measurable_id)

private theorem measurable_implementation (p : Program S n) :
    Calls.MeasurableFamily (implementation p) := by
  let A : ℕ × ((S × History n) × History n) → Step n := fun z => nextFuel p z.1 z.2
  have h : Measurable A := measurable_from_prod_countable_right (measurable_nextFuel p)
  exact h.comp (measurable_fst.fst.fst.prodMk
    ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd))

section FirstCall

private def returns (a : Step n) : Bool := a.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

private theorem measurable_returns : Measurable (@returns n) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private def atReturn (p : Protocol n) : RunState n → Bool
  | .running h _ _ => returns (p.next h)
  | .returned .. => false

private theorem measurable_atReturn (p : Protocol n) : Measurable (atReturn p) := by
  have hc : Measurable (@Replay.stateCode n) := comap_measurable _
  have h : Measurable (Sum.elim (fun z : History n × QueryHistory n × ℕ => returns (p.next z.1))
      (fun _ : History n × Division n × ℕ => false)) :=
    ((measurable_returns).comp (p.measurable_next.comp measurable_fst)).sumElim measurable_const
  have he : atReturn p = (fun z : Replay.StateCode n => z.elim
      (fun r => returns (p.next r.1)) (fun _ => false)) ∘ Replay.stateCode := by
    funext x
    cases x <;> rfl
  rw [he]
  exact h.comp hc

private def hit (p : Protocol n) : Set (RunState n) := {state | atReturn p state = true}

private theorem measurableSet_hit (p : Protocol n) : MeasurableSet (hit p) :=
  (measurable_atReturn p) (measurableSet_singleton true)

private theorem hits_running {p : Protocol n} {h : History n} {q : QueryHistory n} {d : ℕ} :
    (.running h q d : RunState n) ∈ hit p ↔ ∃ D, p.next h = .inr (.inr D) := by
  cases hx : p.next h with
  | inl a => simp [hit,atReturn,returns,hx]
  | inr a => cases a <;> simp [hit,atReturn,returns,hx]

private structure FirstCall (p : Program S n) where
  fuel : ℕ
  state : S
  history : History n
  queries : QueryHistory n
  profile : Profile n
  policy : CutPolicy n
  active : p.done state = .inl ()

private def FirstCall.initial {p : Program S n} (a : FirstCall p) : RunState n :=
  .running a.history a.queries 0

private def FirstCall.child {p : Program S n} (a : FirstCall p) := p.child (a.state,a.history)

private def FirstCall.whole {p : Program S n} (a : FirstCall p) :=
  implementation p ((a.fuel+1,a.state),a.history)

private def FirstCall.head {p : Program S n} (a : FirstCall p) (seed : Seed) : ℕ → RunState n :=
  a.child.runFrom a.profile a.policy seed a.initial

private def FirstCall.run {p : Program S n} (a : FirstCall p) (seed : Seed) : ℕ → RunState n :=
  a.whole.runFrom a.profile a.policy seed a.initial

private def FirstCall.phase {p : Program S n} (a : FirstCall p) (cutoff : ℕ) : Replay.PhaseCursor n :=
  ⟨a.child,a.profile,a.policy,a.initial,cutoff,hit a.child⟩

private structure PendingAt {p : Program S n} (a : FirstCall p) (seed : Seed) (t : ℕ) where
  history : History n
  queries : QueryHistory n
  draws : ℕ
  head : a.head seed t = .running history queries draws
  whole : a.run seed t = .running history queries draws
  observ : observed p a.state a.history history = ((a.state,a.history),.inl history)
  afterStart : a.history.1 ≤ history.1

private theorem pending_next {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (h : PendingAt a seed t) :
    a.whole.next h.history = substituteReturn p.handoffAgent (a.child.next h.history) := by
  change nextFuel p (a.fuel+1) ((a.state,a.history),h.history) = _
  simp only [nextFuel,a.active,h.observ,selectNext,FirstCall.child]
  rfl

private theorem pending_push {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (h : PendingAt a seed t) (e : Event n) :
    observed p a.state a.history (h.history.push e) =
      ((a.state,a.history),receiveAction p a.state h.history e (a.child.next h.history)) := by
  rw [observed_push _ _ _ _ _ h.afterStart,h.observ]
  rfl

private theorem before_hit {p : Program S n} (a : FirstCall p) (seed : Seed) (t : ℕ)
    (hs : ∀ u < t, a.head seed u ∉ hit a.child) : Nonempty (PendingAt a seed t) := by
  induction t with
  | zero => exact ⟨⟨a.history,a.queries,0,rfl,rfl,Calls.scan_of_le _ _ _ _ le_rfl,le_rfl⟩⟩
  | succ t ih =>
    obtain ⟨h⟩ := ih (fun u hu => hs u (hu.trans (Nat.lt_succ_self t)))
    have hhit : (.running h.history h.queries h.draws : RunState n) ∉ hit a.child :=
      h.head ▸ hs t (Nat.lt_succ_self t)
    have hr := pending_next h
    have hp (e : Event n) (tr : QueryHistory n) (d : ℕ)
        (hhead : a.child.advance a.profile a.policy seed (.running h.history h.queries h.draws) =
          .running (h.history.push e) tr d)
        (hra : a.whole.advance a.profile a.policy seed (.running h.history h.queries h.draws) =
          .running (h.history.push e) tr d)
        (hobs : receiveAction p a.state h.history e (a.child.next h.history) = .inl (h.history.push e)) :
        Nonempty (PendingAt a seed (t+1)) := by
      refine ⟨⟨h.history.push e,tr,d,?_,?_,?_,h.afterStart.trans (Nat.le_succ _)⟩⟩
      · exact (congrArg (a.child.advance a.profile a.policy seed) h.head).trans hhead
      · exact (congrArg (a.whole.advance a.profile a.policy seed) h.whole).trans hra
      · rw [pending_push h,hobs]
    cases hq : a.child.next h.history with
    | inl q =>
      cases q with
      | inl q =>
        let v := (a.profile q.1).eval q.2.1 q.2.2
        exact hp (.inl (q,v)) (h.queries.push (.inl (q,v))) h.draws
          (by simp [Protocol.advance,hq,v])
          (by simp [Protocol.advance,hr,hq,substituteReturn,v])
          (by simp [hq,receiveAction])
      | inr q =>
        let y := a.policy.reply (h.queries,q)
        exact hp (.inr (.inl (q,y))) (h.queries.push (.inr (q,y))) h.draws
          (by simp [Protocol.advance,hq,y])
          (by simp [Protocol.advance,hr,hq,substituteReturn,y])
          (by simp [hq,receiveAction])
    | inr act =>
      cases act with
      | inl d =>
        cases d
        exact hp (.inr (.inr (seed h.draws))) h.queries (h.draws+1)
          (by simp [Protocol.advance,hq])
          (by simp [Protocol.advance,hr,hq,substituteReturn])
          (by simp [hq,receiveAction])
      | inr D => exact (hhit (hits_running.2 ⟨D,hq⟩)).elim

private theorem FirstCall.keepsCursor {p : Program S n} (a : FirstCall p) (k : ℕ) :
    (a.phase k).KeepsCursor := by
  intro seed
  obtain ⟨r⟩ := before_hit a seed ((a.phase k).checkpointTime seed)
    ((a.phase k).checkpointTime_spec seed).2.2
  exact ⟨r.history,r.queries,r.draws,r.head⟩

private def afterHistory {p : Program S n} (h : History n) : History n :=
  h.push (.inl (padding p.handoffAgent))

private def afterQueries {p : Program S n} (tr : QueryHistory n) : QueryHistory n :=
  tr.push (.inl (padding p.handoffAgent))

private theorem handoff_tick {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (D : Division n) (hd : a.child.next r.history = .inr (.inr D)) :
    let s := p.handoff (a.state,r.history,D)
    a.head seed (t+1) = .returned r.history D r.queries.1 ∧
      a.run seed (t+1) = .running (afterHistory (p := p) r.history) (afterQueries (p := p) r.queries) r.draws ∧
      observed p a.state a.history (afterHistory (p := p) r.history) =
        ((a.state,a.history),.inr (s,afterHistory (p := p) r.history)) := by
  refine ⟨?_,?_,?_⟩
  · have h : a.head seed (t+1) = a.child.advance a.profile a.policy seed (a.head seed t) := rfl
    rw [h,r.head,Protocol.advance,hd]
  · have h : a.run seed (t+1) = a.whole.advance a.profile a.policy seed (a.run seed t) := rfl
    rw [h,r.whole]
    simp only [Protocol.advance,pending_next r,hd,substituteReturn,CakeMeasure.eval_self]
    rfl
  · rw [afterHistory,pending_push r,hd]
    rfl

private def activeAgain {p : Program S n} (a : FirstCall p) (s : S) (entry h : History n) : Prop :=
  a.history.1 ≤ h.1 ∧ observed p a.state a.history h = ((a.state,a.history),.inr (s,entry))

private theorem activeAgain_push {p : Program S n} {a : FirstCall p} {s : S} {entry h : History n}
    (hh : activeAgain a s entry h) (e : Event n) : activeAgain a s entry (h.push e) := by
  refine ⟨hh.1.trans (Nat.le_succ _),?_⟩
  rw [observed_push _ _ _ _ _ hh.1,hh.2]
  rfl

private theorem activeAgain_next {p : Program S n} {a : FirstCall p} {s : S} {entry h : History n}
    (hh : activeAgain a s entry h) : a.whole.next h = (implementation p ((a.fuel,s),entry)).next h := by
  change nextFuel p (a.fuel+1) ((a.state,a.history),h) = _
  simp only [nextFuel,a.active,hh.2,selectNext]
  rfl

private def stayed {p : Program S n} (a : FirstCall p) (s : S) (entry : History n) : RunState n → Prop
  | .running h _ _ => activeAgain a s entry h
  | .returned .. => True

private theorem postAdvance {p : Program S n} {a : FirstCall p} {s : S} {entry : History n}
    (seed : Seed) (state : RunState n) (hh : stayed a s entry state) :
    let v := implementation p ((a.fuel,s),entry)
    a.whole.advance a.profile a.policy seed state = v.advance a.profile a.policy seed state ∧
      stayed a s entry (v.advance a.profile a.policy seed state) := by
  cases state with
  | returned h D q => exact ⟨rfl,trivial⟩
  | running h tr d =>
    have hm : activeAgain a s entry h := hh
    constructor
    · rw [Protocol.advance,Protocol.advance,activeAgain_next hm]
    · simp only [Protocol.advance]
      split
      · exact activeAgain_push hm _
      · exact activeAgain_push hm _
      · exact activeAgain_push hm _
      · trivial

private theorem runFrom_add (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (u : RunState n) (t k : ℕ) :
    p.runFrom profile policy seed u (t+k) =
      p.runFrom profile policy seed (p.runFrom profile policy seed u t) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (p.advance profile policy seed) ih

private theorem post_handoff {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (D : Division n) (hd : a.child.next r.history = .inr (.inr D)) (k : ℕ) :
    let s := p.handoff (a.state,r.history,D)
    let H := afterHistory (p := p) r.history
    let T := afterQueries (p := p) r.queries
    let v := implementation p ((a.fuel,s),H)
    a.run seed (t+1+k) = Replay.offsetCursor r.draws
      (v.runFrom a.profile a.policy (Replay.seedTail r.draws seed) (.running H T 0) k) ∧
      stayed a s H (a.run seed (t+1+k)) := by
  obtain ⟨_,hraw,hseen⟩ := handoff_tick r D hd
  let s := p.handoff (a.state,r.history,D)
  let H := afterHistory (p := p) r.history
  let T := afterQueries (p := p) r.queries
  let v := implementation p ((a.fuel,s),H)
  change a.run seed (t+1+k) = Replay.offsetCursor r.draws
    (v.runFrom a.profile a.policy (Replay.seedTail r.draws seed) (.running H T 0) k) ∧ _
  rw [← Replay.runFrom_seedTail]
  change a.run seed (t+1+k) = v.runFrom a.profile a.policy seed (.running H T r.draws) k ∧ _
  induction k with
  | zero =>
    refine ⟨hraw,?_⟩
    rw [hraw]
    exact ⟨r.afterStart.trans (Nat.le_succ _),hseen⟩
  | succ k ih =>
    obtain ⟨he,hs⟩ := ih
    have hnext := postAdvance (s := s) (entry := H) seed (a.run seed (t+1+k)) hs
    change a.whole.advance a.profile a.policy seed (a.run seed (t+1+k)) =
      v.advance a.profile a.policy seed (v.runFrom a.profile a.policy seed (.running H T r.draws) k) ∧
      stayed a s H (a.whole.advance a.profile a.policy seed (a.run seed (t+1+k)))
    rw [← he,hnext.1]
    exact ⟨rfl,hnext.2⟩

end FirstCall

section Pointwise

private def restInput {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (D : Division n) : (ℕ × S) × History n :=
  ((a.fuel,p.handoff (a.state,r.history,D)),afterHistory (p := p) r.history)

private def restRun {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (D : Division n) (k : ℕ) : RunState n :=
  (implementation p (restInput r D)).runFrom a.profile a.policy (Replay.seedTail r.draws seed)
    (.running (afterHistory (p := p) r.history) (afterQueries (p := p) r.queries) 0) k

private theorem post_eq {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (D : Division n) (hd : a.child.next r.history = .inr (.inr D)) (k : ℕ) :
    a.run seed (t+1+k) = Replay.offsetCursor r.draws (restRun r D k) :=
  (post_handoff r D hd k).1

private def ReadyRest {gap : ℕ} {p : Program S n} (a : FirstCall p) (bound total : Cost)
    (credit : S → Cost) (final : History n → Division n → Prop) : Prop :=
  ∀ seed t (r : PendingAt a seed t) D, a.child.next r.history = .inr (.inr D) →
    let input := restInput r D
    CertifiedAt gap (implementation p input) a.profile a.policy input.2
      (afterQueries (p := p) r.queries) (credit input.1.2) final ∧
      bound + 1 + credit input.1.2 ≤ total

private theorem phase_cases {p : Program S n} (a : FirstCall p) (seed : Seed) (t : ℕ) :
    ((∀ u < t, a.head seed u ∉ hit a.child) ∧ Nonempty (PendingAt a seed t)) ∨
    ∃ (u k : ℕ) (r : PendingAt a seed u) (D : Division n),
      a.child.next r.history = .inr (.inr D) ∧ t = u+1+k := by
  let ph := a.phase t
  let u := ph.checkpointTime seed
  have hs := ph.checkpointTime_spec seed
  have hl : u ≤ t := hs.1
  obtain ⟨r⟩ := before_hit a seed u hs.2.2
  rcases lt_or_eq_of_le hl with hlt | he
  · have hh : a.head seed u ∈ hit a.child := hs.2.1.resolve_left (ne_of_lt hlt)
    rw [r.head] at hh
    obtain ⟨D,hD⟩ := hits_running.1 hh
    exact Or.inr ⟨u,t-(u+1),r,D,hD,by omega⟩
  · have hn : ∀ i < u, a.head seed i ∉ hit a.child := hs.2.2
    have hr : Nonempty (PendingAt a seed u) := ⟨r⟩
    rw [he] at hn hr
    exact Or.inl ⟨hn,hr⟩

private theorem composed_legal {gap : ℕ} {p : Program S n} {a : FirstCall p}
    (bound total : Cost) (credit : S → Cost) (final : History n → Division n → Prop)
    (hHead : AtStartLegal a.child a.profile a.policy a.history a.queries)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    AtStartLegal a.whole a.profile a.policy a.history a.queries := by
  intro seed t h tr d hh
  change a.run seed t = .running h tr d at hh
  rcases phase_cases a seed t with ⟨_,⟨r⟩⟩ | ⟨u,k,r,D,hD,ht⟩
  · have hs : h = r.history := (RunState.running.inj (hh.symm.trans r.whole)).1
    rw [hs,pending_next r]
    have hl := hHead seed t r.history r.queries r.draws r.head
    cases hact : a.child.next r.history with
    | inl q =>
      cases q <;> simpa only [hact,substituteReturn] using hl
    | inr act =>
      cases act
      · exact trivial
      · exact le_rfl
  · have hstay := (post_handoff r D hD k).2
    rw [ht] at hh
    rw [hh] at hstay
    rw [activeAgain_next hstay]
    have hrun := (post_eq r D hD k).symm.trans hh
    cases hlocal : restRun r D k with
    | returned H V q => rw [hlocal] at hrun; cases hrun
    | running H T d' =>
      rw [hlocal] at hrun
      obtain ⟨rfl,_,_⟩ := RunState.running.inj hrun
      exact (hRest seed u r D hD).1.1 _ _ _ _ _ hlocal

private theorem composed_returns {gap : ℕ} {p : Program S n} {a : FirstCall p}
    (bound total : Cost) (credit : S → Cost) (final : History n → Division n → Prop)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    AmongReturns a.whole a.profile a.policy a.history a.queries final := by
  intro seed t h A q hh
  change a.run seed t = .returned h A q at hh
  rcases phase_cases a seed t with ⟨_,⟨r⟩⟩ | ⟨u,k,r,D,hD,ht⟩
  · cases hh.symm.trans r.whole
  · rw [ht] at hh
    have hrun := (post_eq r D hD k).symm.trans hh
    cases hlocal : restRun r D k with
    | running H T d => rw [hlocal] at hrun; cases hrun
    | returned H V q' =>
      rw [hlocal] at hrun
      obtain ⟨rfl,rfl,_⟩ := RunState.returned.inj hrun
      exact (hRest seed u r D hD).1.2.1 _ _ _ _ _ hlocal

private def Progress (q : ℕ) (s : RunState n) : Prop :=
  q < s.queryCount ∨ ∃ h D r, s = .returned h D r

private theorem offset_progress (q d : ℕ) (s : RunState n) :
    Progress q (Replay.offsetCursor d s) ↔ Progress q s := by
  cases s <;> simp [Progress,Replay.offsetCursor,RunState.queryCount]

private theorem progress_at_head {p : Program S n} {a : FirstCall p} {seed : Seed} {t : ℕ}
    (r : PendingAt a seed t) (noEarlier : ∀ u < t, a.head seed u ∉ hit a.child)
    (b : ℕ) (hp : Progress r.queries.1 (a.head seed (t+b))) :
    ∃ j ≤ b, Progress r.queries.1 (a.run seed (t+j)) := by
  let ph := a.phase (t+b)
  let s := ph.checkpointTime seed
  have hs := ph.checkpointTime_spec seed
  change s ≤ t+b ∧ (s = t+b ∨ a.head seed s ∈ hit a.child) ∧
    (∀ u < s, a.head seed u ∉ hit a.child) at hs
  obtain ⟨f⟩ := before_hit a seed s hs.2.2
  rcases lt_or_eq_of_le hs.1 with hlt | he
  · have hh := hs.2.1.resolve_left (ne_of_lt hlt)
    have ht : t ≤ s := le_of_not_gt fun h => noEarlier s h hh
    rw [f.head] at hh
    obtain ⟨D,hD⟩ := hits_running.1 hh
    have hmono := Replay.monotone_queryCount_runFrom a.child a.profile a.policy seed a.initial ht
    change (a.head seed t).queryCount ≤ (a.head seed s).queryCount at hmono
    rw [r.head,f.head] at hmono
    have hq : r.queries.1 ≤ f.queries.1 := hmono
    refine ⟨s+1-t,by omega,Or.inl ?_⟩
    rw [show t+(s+1-t) = s+1 by omega,(handoff_tick f D hD).2.1]
    exact Nat.lt_succ_of_le hq
  · refine ⟨b,le_rfl,?_⟩
    rw [← he,f.head] at hp
    rw [← he,f.whole]
    exact hp

private theorem composed_progress {gap : ℕ} {p : Program S n} {a : FirstCall p}
    (bound total : Cost) (credit : S → Cost) (final : History n → Division n → Prop)
    (hHead : Calls.StartProgress a.child a.profile a.policy a.history a.queries gap)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    Calls.StartProgress a.whole a.profile a.policy a.history a.queries gap := by
  intro seed t h tr d hh
  change a.run seed t = .running h tr d at hh
  change ∃ j ≤ gap + 1, Progress tr.1 (a.run seed (t+j))
  rcases phase_cases a seed t with ⟨hn,⟨r⟩⟩ | ⟨u,k,r,D,hD,ht⟩
  · have htr : tr = r.queries := (RunState.running.inj (hh.symm.trans r.whole)).2.1
    rw [htr]
    obtain ⟨b,hb,hp⟩ := hHead seed t r.history r.queries r.draws r.head
    obtain ⟨j,hj,hj'⟩ := progress_at_head r hn b hp
    exact ⟨j,hj.trans hb,hj'⟩
  · rw [ht] at hh ⊢
    have he := (post_eq r D hD k).symm.trans hh
    cases hl : restRun r D k with
    | returned H A q => rw [hl] at he; cases he
    | running H T d' =>
      rw [hl] at he
      have htr : T = tr := (RunState.running.inj he).2.1
      have hc := (hRest seed u r D hD).1.2.2.2.2
      obtain ⟨j,hj,hp⟩ := hc _ _ _ _ _ hl
      refine ⟨j,hj,?_⟩
      rw [Nat.add_assoc,post_eq r D hD (k+j),offset_progress,← htr]
      exact hp

end Pointwise

section Probabilistic

private abbrev Remainder (S : Type*) (n : ℕ) := Unit ⊕ (S × History n × QueryHistory n)

private def restChoice {p : Program S n} (a : FirstCall p) (h : History n) (tr : QueryHistory n) :
    Step n → Remainder S n
  | .inr (.inr D) => .inr (p.handoff (a.state,h,D),afterHistory (p := p) h,afterQueries (p := p) tr)
  | _ => .inl ()

private theorem measurable_restChoice {p : Program S n} (a : FirstCall p) :
    Measurable (fun z : (History n × QueryHistory n) × Step n => restChoice a z.1.1 z.1.2 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_const
  · apply Replay.measurable_prod_sum
    · exact measurable_const
    · have hH : Measurable (fun h : History n => afterHistory (p := p) h) :=
        Replay.measurable_historyPush.comp (measurable_id.prodMk measurable_const)
      have hQ : Measurable (fun t : QueryHistory n => afterQueries (p := p) t) :=
        Replay.measurable_historyPush.comp (measurable_id.prodMk measurable_const)
      exact measurable_inr.comp ((p.handoff_measurable.comp (measurable_const.prodMk
        (measurable_fst.fst.prodMk measurable_snd))).prodMk
          ((hH.comp measurable_fst.fst).prodMk (hQ.comp measurable_fst.snd)))

private def inspectRest {p : Program S n} (a : FirstCall p) : RunState n → Remainder S n
  | .running H T _ => restChoice a H T (a.child.next H)
  | .returned .. => .inl ()

private theorem measurable_inspectRest {p : Program S n} (a : FirstCall p) :
    Measurable (inspectRest a) := by
  have hrun : Measurable (fun z : History n × QueryHistory n × ℕ => restChoice a z.1 z.2.1 (a.child.next z.1)) :=
    (measurable_restChoice a).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
      (a.child.measurable_next.comp measurable_fst))
  have h : Measurable (Sum.elim
      (fun z : History n × QueryHistory n × ℕ => restChoice a z.1 z.2.1 (a.child.next z.1))
      (fun _ : History n × Division n × ℕ => (.inl () : Remainder S n))) :=
    hrun.sumElim measurable_const
  have he : inspectRest a = (fun z : Replay.StateCode n => z.elim
      (fun r => restChoice a r.1 r.2.1 (a.child.next r.1)) (fun _ => .inl ())) ∘ Replay.stateCode := by
    funext x
    cases x <;> rfl
  rw [he]
  exact h.comp (comap_measurable (@Replay.stateCode n))

private def observer {p : Program S n} (a : FirstCall p) (z : ℕ × RunState n) : Remainder S n :=
  inspectRest a z.2

private theorem measurable_observer {p : Program S n} (a : FirstCall p) : Measurable (observer a) :=
  (measurable_inspectRest a).comp measurable_snd

private theorem checkpoint_eq {p : Program S n} (a : FirstCall p) (N : ℕ) (seed : Seed)
    {t : ℕ} (ht : (a.phase N).checkpointTime seed = t) (r : PendingAt a seed t) :
    (a.phase N).checkpoint seed = (t,.running r.history r.queries r.draws) := by
  rw [Replay.PhaseCursor.checkpoint,ht]
  exact congrArg (Prod.mk t) r.head

private def tailInput {p : Program S n} (a : FirstCall p) (z : S × History n × QueryHistory n) :
    ((ℕ × S) × History n) × RunState n :=
  (((a.fuel,z.1),z.2.1),.running z.2.1 z.2.2 0)

private theorem measurable_tailInput {p : Program S n} (a : FirstCall p) : Measurable (tailInput a) := by
  have hr : Measurable (fun z : S × History n × QueryHistory n => RunState.running z.2.1 z.2.2 0) := by
    apply measurable_comap_iff.2
    exact measurable_inl.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))
  exact ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst).prodMk hr

private def continuationRun {p : Program S n} (a : FirstCall p) (z : S × History n × QueryHistory n)
    (seed : Seed) : ℕ → RunState n :=
  let x := tailInput a z
  (implementation p x.1).runFrom a.profile a.policy seed x.2

private theorem measurable_continuationRun {p : Program S n} (a : FirstCall p) (t : ℕ) :
    Measurable (fun z : Seed × (S × History n × QueryHistory n) => continuationRun a z.2 z.1 t) :=
  (Calls.measurable_family_runFrom _ (measurable_implementation p) a.profile a.policy t).comp
    (((measurable_tailInput a).comp measurable_snd).prodMk measurable_fst)

private def continuationCost {p : Program S n} (a : FirstCall p) (N : ℕ) (z : Remainder S n × Seed) : Cost :=
  z.1.elim (fun _ => 0) (fun obs => ↑((continuationRun a obs z.2 N).queryCount - obs.2.2.1))

set_option maxHeartbeats 2400000 in
private theorem measurable_continuationCost {p : Program S n} (a : FirstCall p) (N : ℕ) :
    Measurable (continuationCost a N) := by
  let f : Seed × Remainder S n → Cost := fun z => continuationCost a N (z.2,z.1)
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · exact measurable_const
    · let Z := Seed × (S × History n × QueryHistory n)
      have hr : Measurable (fun z : Z => (continuationRun a z.2 z.1 N).queryCount) :=
        Replay.measurable_queryCount.comp (measurable_continuationRun a N)
      have hq : Measurable (fun z : Z => z.2.2.2.1) :=
        Replay.measurable_queryCount.comp ((measurable_tailInput a).snd.comp measurable_snd)
      exact (measurable_of_countable (fun vals : ℕ × ℕ => ((vals.1-vals.2 : ℕ) : Cost))).comp
        (hr.prodMk hq)
  exact hf.comp (measurable_swap : Measurable (Prod.swap : Remainder S n × Seed → Seed × Remainder S n))

private def continuationCredit (credit : S → Cost)
    (z : Remainder S n) : Cost := z.elim (fun _ => 0) (fun obs => credit obs.1)

private theorem prefixCharge_mono (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (initial : RunState n) : Monotone (Calls.PrefixCharge p profile policy seed initial) := by
  intro t k h
  unfold Calls.PrefixCharge
  exact_mod_cast Nat.sub_le_sub_right (Replay.monotone_queryCount_runFrom p profile policy seed initial h) _

private theorem headCost_pointwise {p : Program S n} (a : FirstCall p) (seed : Seed) (N : ℕ) :
    Calls.PrefixCharge a.whole a.profile a.policy seed a.initial N ≤
      Calls.PrefixCharge a.child a.profile a.policy seed a.initial N + 1 +
        (a.phase N).postCost (observer a) (continuationCost a N) seed := by
  let ph := a.phase N
  let t := ph.checkpointTime seed
  have hs := ph.checkpointTime_spec seed
  change t ≤ N ∧ (t = N ∨ a.head seed t ∈ hit a.child) ∧ (∀ u < t, a.head seed u ∉ hit a.child) at hs
  obtain ⟨r⟩ := before_hit a seed t hs.2.2
  rcases lt_or_eq_of_le hs.1 with hlt | hEq
  · have hcall := hs.2.1.resolve_left (ne_of_lt hlt)
    rw [r.head] at hcall
    obtain ⟨D,hD⟩ := hits_running.1 hcall
    let k := N-(t+1)
    have hk : N = t+1+k := by omega
    have he := post_eq r D hD k
    have hcostHead : a.head seed N = .returned r.history D r.queries.1 :=
      Replay.runFrom_return_absorbing a.child a.profile a.policy seed a.initial
        (handoff_tick r D hD).1 (Nat.succ_le_of_lt hlt)
    let input := restInput r D
    let v := implementation p input
    let tail := Replay.seedTail r.draws seed
    let state := RunState.running (afterHistory (p := p) r.history) (afterQueries (p := p) r.queries) 0
    have hmono := prefixCharge_mono v a.profile a.policy tail state (show k ≤ N from Nat.sub_le _ _)
    have hpost : (a.phase N).postCost (observer a) (continuationCost a N) seed =
        Calls.PrefixCharge v a.profile a.policy tail state N := by
      have hchk := checkpoint_eq a N seed (t := t) rfl r
      rw [Replay.PhaseCursor.postCost,hchk,Replay.PhaseCursor.cursor,hchk]
      simp only [observer,inspectRest,hD,restChoice,continuationCost,Sum.elim_inr]
      rfl
    rw [hpost]
    refine le_trans ?_ (add_le_add_right hmono _)
    have hb := Replay.monotone_queryCount_runFrom a.child a.profile a.policy seed a.initial (Nat.zero_le t)
    change a.queries.1 ≤ (a.head seed t).queryCount at hb
    rw [r.head] at hb
    have hv := Replay.monotone_queryCount_runFrom v a.profile a.policy tail state (Nat.zero_le k)
    change r.queries.1+1 ≤ (restRun r D k).queryCount at hv
    simp only [Calls.PrefixCharge]
    change (↑((a.run seed N).queryCount-a.queries.1) : Cost) ≤
      ↑((a.head seed N).queryCount-a.queries.1) + 1 +
        ↑((restRun r D k).queryCount-(r.queries.1+1))
    have H : (a.run seed N).queryCount = (restRun r D k).queryCount := by
      rw [hk,he]
      cases restRun r D k <;> rfl
    rw [H,hcostHead]
    change (↑((restRun r D k).queryCount-a.queries.1) : Cost) ≤
      ↑(r.queries.1-a.queries.1) + 1 + ↑((restRun r D k).queryCount-(r.queries.1+1))
    have Hn : (restRun r D k).queryCount-a.queries.1 =
        (r.queries.1-a.queries.1)+1+((restRun r D k).queryCount-(r.queries.1+1)) := by
      change a.queries.1 ≤ r.queries.1 at hb
      omega
    rw [Hn]
    norm_num
  · have he : a.run seed N = a.head seed N := by rw [← hEq,r.whole,r.head]
    have hc : Calls.PrefixCharge a.whole a.profile a.policy seed a.initial N =
        Calls.PrefixCharge a.child a.profile a.policy seed a.initial N :=
      congrArg (fun x : RunState n => ((x.queryCount-a.queries.1 : ℕ) : Cost)) he
    rw [hc]
    exact (le_self_add ..).trans (le_self_add ..)

private theorem remainder_mean {gap : ℕ} {p : Program S n} {a : FirstCall p} (bound total : Cost)
    (credit : S → Cost) (final : History n → Division n → Prop) (N : ℕ)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    (∫⁻ seed, (a.phase N).postCost (observer a) (continuationCost a N) seed ∂seedLaw) ≤
      ∫⁻ seed, continuationCredit credit (observer a ((a.phase N).checkpoint seed)) ∂seedLaw := by
  apply (a.phase N).expected_postCost_le (measurableSet_hit _) (a.keepsCursor N)
    (measurable_observer a) (measurable_continuationCost a N) (continuationCredit credit)
  intro seed
  let t := (a.phase N).checkpointTime seed
  obtain ⟨r⟩ := before_hit a seed t ((a.phase N).checkpointTime_spec seed).2.2
  rw [checkpoint_eq a N seed (t := t) rfl r]
  simp only [observer, inspectRest]
  cases ht : a.child.next r.history with
  | inl q => simp [restChoice,continuationCost,continuationCredit]
  | inr act =>
    cases act with
    | inl _ => simp [restChoice,continuationCost,continuationCredit]
    | inr D =>
      have hspec := (hRest seed t r D ht).1.2.2.2.1
      refine le_trans (lintegral_mono fun seed => ?_) hspec
      apply le_iSup (f := fun l => Calls.PrefixCharge _ _ _ seed _ l) N

private theorem remainder_credit {gap : ℕ} {p : Program S n} {a : FirstCall p} (bound total : Cost)
    (credit : S → Cost) (final : History n → Division n → Prop) (N : ℕ)
    (h0 : bound+1 ≤ total) (hRest : ReadyRest (gap := gap) a bound total credit final) (seed : Seed) :
    bound+1+continuationCredit credit (observer a ((a.phase N).checkpoint seed)) ≤ total := by
  let t := (a.phase N).checkpointTime seed
  obtain ⟨r⟩ := before_hit a seed t ((a.phase N).checkpointTime_spec seed).2.2
  rw [checkpoint_eq a N seed (t := t) rfl r]
  simp only [observer, inspectRest]
  cases ht : a.child.next r.history with
  | inl q => simpa [restChoice,continuationCredit] using h0
  | inr act =>
    cases act with
    | inl _ => simpa [restChoice,continuationCredit] using h0
    | inr D =>
      exact (hRest seed t r D ht).2

set_option maxHeartbeats 1200000 in
private theorem composed_mean {gap : ℕ} {p : Program S n} {a : FirstCall p}
    (bound total : Cost) (credit : S → Cost) (final : History n → Division n → Prop)
    (h0 : bound+1 ≤ total) (hHead : MeanCharge a.child a.profile a.policy a.history a.queries ≤ bound)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    MeanCharge a.whole a.profile a.policy a.history a.queries ≤ total := by
  let _ : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  let q (v : Protocol n) (N : ℕ) (seed : Seed) := Calls.PrefixCharge v a.profile a.policy seed a.initial N
  have hm (v : Protocol n) (N : ℕ) : Measurable (q v N) := by
    have hr : Measurable (fun seed => v.runFrom a.profile a.policy seed a.initial N) :=
      (Replay.measurable_runFrom v a.profile a.policy N).comp (measurable_id.prodMk measurable_const)
    exact (measurable_of_countable (fun u : ℕ => ((u-a.queries.1 : ℕ) : Cost))).comp
      (Replay.measurable_queryCount.comp hr)
  change (∫⁻ seed, ⨆ N, q a.whole N seed ∂seedLaw) ≤ total
  rw [lintegral_iSup (hm a.whole) (fun _ _ hk seed => prefixCharge_mono _ _ _ seed _ hk)]
  apply iSup_le
  intro N
  let post := (a.phase N).postCost (observer a) (continuationCost a N)
  let cap := fun seed => continuationCredit credit (observer a ((a.phase N).checkpoint seed))
  have htmp : (∫⁻ seed, q a.child N seed ∂seedLaw) ≤ bound :=
    (lintegral_mono fun seed => le_iSup (fun l => q a.child l seed) N).trans hHead
  calc
    _ ≤ ∫⁻ seed, q a.child N seed + 1 + post seed ∂seedLaw := lintegral_mono (fun seed => headCost_pointwise a seed N)
    _ = (∫⁻ seed, q a.child N seed ∂seedLaw) + 1 + (∫⁻ seed, post seed ∂seedLaw) := by
      have hpre : Measurable (fun seed => q a.child N seed + (1 : Cost)) :=
        (hm a.child N).add measurable_const
      rw [lintegral_add_left hpre, lintegral_add_left (hm a.child N),
        lintegral_const, measure_univ, mul_one]
    _ ≤ bound + 1 + ∫⁻ seed, cap seed ∂seedLaw :=
      add_le_add (add_le_add_left htmp 1) (remainder_mean bound total credit final N hRest)
    _ = ∫⁻ seed, bound+1+cap seed ∂seedLaw := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := by
      calc
        _ ≤ ∫⁻ _ : Seed, total ∂seedLaw := lintegral_mono (remainder_credit bound total credit final N h0 hRest)
        _ = _ := by rw [lintegral_const,measure_univ,mul_one]

end Probabilistic

section AlmostSure

private def doneTag : RunState n → Bool
  | .running .. => false
  | .returned .. => true

private theorem measurable_doneTag : Measurable (@doneTag n) := by
  have h : Measurable (Sum.elim (fun _ : History n × QueryHistory n × ℕ => false)
      (fun _ : History n × Division n × ℕ => true)) := measurable_const.sumElim measurable_const
  have he : @doneTag n = (fun z : Replay.StateCode n => z.elim (fun _ => false) (fun _ => true)) ∘
      Replay.stateCode := by
    funext x
    cases x <;> rfl
  rw [he]
  exact h.comp (comap_measurable (@Replay.stateCode n))

private theorem doneTag_true {r : RunState n} : doneTag r = true ↔ ∃ h D q, r = .returned h D q := by
  cases r <;> simp [doneTag]

private def continuationFailure {p : Program S n} (a : FirstCall p) (z : Remainder S n × Seed) : Cost := by
  classical
  exact z.1.elim (fun _ => 0) (fun obs => if ∀ t, doneTag (continuationRun a obs z.2 t) = false then 1 else 0)

private theorem measurable_continuationFailure {p : Program S n} (a : FirstCall p) :
    Measurable (continuationFailure a) := by
  let f : Seed × Remainder S n → Cost := fun z => continuationFailure a (z.2,z.1)
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · exact measurable_const
    · apply Measurable.ite
      · simp only [ofPred_forall]
        exact MeasurableSet.iInter fun t =>
          (measurable_doneTag.comp (measurable_continuationRun a t)) (measurableSet_singleton false)
      · exact measurable_const
      · exact measurable_const
  exact hf.comp (measurable_swap : Measurable (Prod.swap : Remainder S n × Seed → Seed × Remainder S n))

private theorem noFailure_iff {p : Program S n} (a : FirstCall p) (x : S × History n × QueryHistory n)
    (seed : Seed) : continuationFailure a (.inr x,seed) = 0 ↔
      ∃ t H D q, continuationRun a x seed t = .returned H D q := by
  classical
  by_cases hs : ∀ t, doneTag (continuationRun a x seed t) = false
  · rw [show continuationFailure a (.inr x,seed) = 1 by simp [continuationFailure,hs]]
    constructor
    · intro h
      exact (one_ne_zero h).elim
    · rintro ⟨t,H,D,q,h⟩
      have ht := doneTag_true.2 ⟨H,D,q,h⟩
      exact (Bool.false_ne_true ((hs t).symm.trans ht)).elim
  · rw [show continuationFailure a (.inr x,seed) = 0 by simp [continuationFailure,hs]]
    constructor
    · intro _
      obtain ⟨t,ht⟩ := not_forall.mp hs
      have ht' : doneTag (continuationRun a x seed t) = true := by
        cases hx : doneTag (continuationRun a x seed t)
        · exact (ht hx).elim
        · rfl
      exact ⟨t,doneTag_true.1 ht'⟩
    · intro _
      rfl

private theorem remainder_noFailure {gap : ℕ} {p : Program S n} {a : FirstCall p} (bound total : Cost)
    (credit : S → Cost) (final : History n → Division n → Prop) (N : ℕ)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    ∀ᵐ seed ∂seedLaw, (a.phase N).postCost (observer a) (continuationFailure a) seed = 0 := by
  have hH := measurableSet_hit a.child
  have hC := a.keepsCursor N
  have hO := measurable_observer a
  have hF := measurable_continuationFailure a
  have hM : Measurable ((a.phase N).postCost (observer a) (continuationFailure a)) :=
    hF.comp ((a.phase N).measurable_postInput hH hC hO)
  apply (lintegral_eq_zero_iff hM).1
  refine le_antisymm ?_ bot_le
  have hle := (a.phase N).expected_postCost_le hH hC hO hF (fun _ => 0) (fun seed => ?_)
  · simpa only [lintegral_zero] using hle
  · let t := (a.phase N).checkpointTime seed
    obtain ⟨r⟩ := before_hit a seed t ((a.phase N).checkpointTime_spec seed).2.2
    rw [checkpoint_eq a N seed (t := t) rfl r]
    simp only [observer,inspectRest]
    cases ht : a.child.next r.history with
    | inl q => simp [restChoice,continuationFailure]
    | inr act =>
      cases act with
      | inl _ => simp [restChoice,continuationFailure]
      | inr D =>
        have hterm := (hRest seed t r D ht).1.2.2.1
        have hs : ∀ᵐ tail ∂seedLaw, continuationFailure a
            (restChoice a r.history r.queries (.inr (.inr D)),tail) = 0 := by
          filter_upwards [hterm] with tail hor
          exact (noFailure_iff a _ tail).2 hor
        rw [lintegral_congr_ae hs,lintegral_zero]

private theorem composed_terminates {gap : ℕ} {p : Program S n} {a : FirstCall p}
    (bound total : Cost) (credit : S → Cost) (final : History n → Division n → Prop)
    (hHead : Terminates a.child a.profile a.policy a.history a.queries)
    (hRest : ReadyRest (gap := gap) a bound total credit final) :
    Terminates a.whole a.profile a.policy a.history a.queries := by
  change ∀ᵐ seed ∂seedLaw, ∃ k H D q, a.run seed k = .returned H D q
  have hAll : ∀ᵐ seed ∂seedLaw, ∀ N : ℕ,
      (a.phase N).postCost (observer a) (continuationFailure a) seed = 0 := by
    rw [ae_all_iff]
    exact fun N => remainder_noFailure bound total credit final N hRest
  filter_upwards [hHead,hAll] with seed ⟨N,H,D,q,hout⟩ hzero
  let ph := a.phase N
  let t := ph.checkpointTime seed
  have hs := ph.checkpointTime_spec seed
  change t ≤ N ∧ (t = N ∨ a.head seed t ∈ hit a.child) ∧ (∀ k < t, a.head seed k ∉ hit a.child) at hs
  obtain ⟨r⟩ := before_hit a seed t hs.2.2
  have hlt : t < N := by
    by_contra! hh
    have he : t = N := le_antisymm hs.1 hh
    have hEq : a.head seed N = .running r.history r.queries r.draws :=
      (congrArg (a.head seed) he).symm.trans r.head
    change a.head seed N = .returned H D q at hout
    cases hEq.symm.trans hout
  have ghit := hs.2.1.resolve_left (ne_of_lt hlt)
  rw [r.head] at ghit
  obtain ⟨A,hA⟩ := hits_running.1 ghit
  have he := hzero N
  have hc := checkpoint_eq a N seed (t := t) rfl r
  rw [Replay.PhaseCursor.postCost,hc,Replay.PhaseCursor.cursor,hc] at he
  simp only [observer,inspectRest,hA,restChoice] at he
  obtain ⟨k,H',A',q',hret⟩ := (noFailure_iff a _ (Replay.seedTail r.draws seed)).1 he
  exact ⟨t+1+k,H',A',q',(post_eq r A hA k).trans (congrArg (Replay.offsetCursor r.draws) hret)⟩

end AlmostSure

private theorem terminal_certified (gap : ℕ) (p : Program S n) (profile : Profile n) (policy : CutPolicy n)
    (fuel : ℕ) (s : S) (h : History n) (tr : QueryHistory n) (D : Division n) (bound : Cost)
    (good : History n → Division n → Prop) (hd : p.done s = .inr D) (hg : good h D) :
    CertifiedAt gap (implementation p ((fuel,s),h)) profile policy h tr bound good := by
  let v := implementation p ((fuel,s),h)
  have hnext (H : History n) : v.next H = .inr (.inr D) := by
    cases fuel <;> simp only [v,implementation,nextFuel,terminal,hd,Sum.elim_inr,id_eq]
  have hRun (seed : Seed) (t : ℕ) : v.runFrom profile policy seed (.running h tr 0) (t+1) =
      .returned h D tr.1 := by
    induction t with
    | zero => simp [Protocol.runFrom,Protocol.advance,hnext]
    | succ t ih =>
      change v.advance profile policy seed (v.runFrom profile policy seed (.running h tr 0) (t+1)) = _
      rw [ih,Protocol.advance]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro seed t H T d hr
    rw [hnext]
    trivial
  · intro seed t H A q hr
    cases t with
    | zero => cases hr
    | succ t =>
      rw [hRun seed t] at hr
      obtain ⟨rfl,rfl,_⟩ := RunState.returned.inj hr
      exact hg
  · exact Filter.Eventually.of_forall (fun seed => ⟨1,h,D,tr.1,hRun seed 0⟩)
  · have hQ (seed : Seed) (t : ℕ) : Calls.PrefixCharge v profile policy seed (.running h tr 0) t = 0 := by
      cases t with
      | zero => simp [Calls.PrefixCharge,Protocol.runFrom]
      | succ t => simp [Calls.PrefixCharge,hRun seed t,RunState.queryCount]
    change (∫⁻ seed, ⨆ t, Calls.PrefixCharge v profile policy seed (.running h tr 0) t ∂seedLaw) ≤ bound
    simp [hQ]
  · intro seed t H T d hr
    cases t with
    | zero => exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),Or.inr ⟨_,_,_,hRun seed 0⟩⟩
    | succ t => rw [hRun seed t] at hr; cases hr


set_option maxHeartbeats 1200000 in
theorem compileAt (gap : ℕ) (program : Program S n) :
    ∃ family : (ℕ × S) × History n → Protocol n, Calls.MeasurableFamily family ∧
      ∀ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile →
        ∀ (invariant : S → History n → Prop) (final : History n → Division n → Prop)
          (rank : S → ℕ) (credit bound : S → Cost),
          (∀ s h D, invariant s h → program.done s = .inr D → final h D) →
          (∀ s h tr, invariant s h → program.done s = .inl () →
            0 < rank s ∧ bound s + 1 ≤ credit s ∧
            CertifiedAt gap (program.child (s,h)) profile policy h tr (bound s) (fun H A =>
              let next := program.handoff (s,H,A)
              invariant next (H.push (.inl (padding program.handoffAgent))) ∧
                rank next < rank s ∧ bound s + 1 + credit next ≤ credit s)) →
          ∀ (fuel : ℕ) (s : S) (h : History n) (tr : QueryHistory n),
            invariant s h → rank s ≤ fuel →
            CertifiedAt gap (family ((fuel,s),h)) profile policy h tr (credit s) final := by
  refine ⟨implementation program,measurable_implementation program,?_⟩
  intro profile policy hpolicy invariant final rank credit bound hdone hcall fuel
  induction fuel with
  | zero =>
    intro s h tr hs hRank
    cases hd : program.done s with
    | inr D => exact terminal_certified gap program profile policy 0 s h tr D (credit s) final hd (hdone s h D hs hd)
    | inl u =>
      cases u
      have hpos := (hcall s h tr hs hd).1
      omega
  | succ fuel ih =>
    intro s h tr hs hRank
    cases hd : program.done s with
    | inr D => exact terminal_certified gap program profile policy (fuel+1) s h tr D (credit s) final hd (hdone s h D hs hd)
    | inl u =>
      cases u
      let a : FirstCall program := ⟨fuel,s,h,tr,profile,policy,hd⟩
      obtain ⟨_,h0,hHead⟩ := hcall s h tr hs hd
      have hRest : ReadyRest (gap := gap) a (bound s) (credit s) credit final := by
        intro seed t r D hD
        have hout := (handoff_tick r D hD).1
        obtain ⟨hI,hR,hC⟩ := hHead.2.1 seed (t+1) r.history D r.queries.1 hout
        have hF : rank (program.handoff (s,r.history,D)) ≤ fuel := by omega
        exact ⟨ih _ _ _ hI hF,hC⟩
      refine ⟨composed_legal (a := a) _ _ _ _ hHead.1 hRest,composed_returns (a := a) _ _ _ _ hRest,
        composed_terminates (a := a) _ _ _ _ hHead.2.2.1 hRest,
        composed_mean (a := a) _ _ _ _ h0 hHead.2.2.2.1 hRest,
        composed_progress (a := a) _ _ _ _ hHead.2.2.2.2 hRest⟩


theorem compile (program : Program S n) :
    ∃ family : (ℕ × S) × History n → Protocol n, Calls.MeasurableFamily family ∧
      ∀ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile →
        ∀ (invariant : S → History n → Prop) (final : History n → Division n → Prop)
          (rank : S → ℕ) (credit bound : S → Cost),
          (∀ s h D, invariant s h → program.done s = .inr D → final h D) →
          (∀ s h tr, invariant s h → program.done s = .inl () →
            0 < rank s ∧ bound s + 1 ≤ credit s ∧
            Certified (program.child (s,h)) profile policy h tr (bound s) (fun H A =>
              let next := program.handoff (s,H,A)
              invariant next (H.push (.inl (padding program.handoffAgent))) ∧
                rank next < rank s ∧ bound s + 1 + credit next ≤ credit s)) →
          ∀ (fuel : ℕ) (s : S) (h : History n) (tr : QueryHistory n),
            invariant s h → rank s ≤ fuel →
            Certified (family ((fuel,s),h)) profile policy h tr (credit s) final :=
  compileAt 4 program

/-- Provenance of an inherited cut and any local routed cut in the full physical history. -/
theorem lifted_cuts {m : ℕ} (owner : Agent m → Agent n) (scale : Agent n → ℝ)
    (h : History n) (localHistory : History m) (x : Point) :
    h.HasCut x ∨ localHistory.HasCut x → (Calls.liftHistory scale owner h localHistory).HasCut x := by
  rintro (⟨j,q,hj⟩ | ⟨j,q,hj⟩)
  · refine ⟨Fin.natAdd localHistory.1 j,q,?_⟩
    change Fin.append (Calls.liftEvent scale owner ∘ localHistory.2) h.2
      (Fin.natAdd localHistory.1 j) = _
    rw [Fin.append_right]
    exact hj
  · refine ⟨Fin.castAdd h.1 j,Calls.scaleCut scale owner q,?_⟩
    change Fin.append (Calls.liftEvent scale owner ∘ localHistory.2) h.2 (Fin.castAdd h.1 j) = _
    rw [Fin.append_left]
    exact congrArg (Calls.liftEvent scale owner) hj

private theorem queryCount_lifted {m : ℕ} (owner : Agent m → Agent n) (scale : Agent n → ℝ)
    (h : History n) (tr : QueryHistory n) (state : RunState m) :
    (Calls.liftState scale owner h tr state).queryCount = tr.1 + state.queryCount := by
  cases state with
  | running h' tr' d => exact Nat.add_comm tr'.1 tr.1
  | returned h' D q => rfl

/-- Convert the certificate of a child at empty entry to a certificate for a routed call at an
arbitrary frozen prefix. The full public query transcript is visible to the physical oracle. -/
theorem routedCertifiedAt {X : Type*} [MeasurableSpace X] {m : ℕ}
    (gap : ℕ) (family : X → Protocol m) (hm : Calls.MeasurableFamily family) :
    ∃ route : Calls.RouteInput X m n → Protocol n, Calls.MeasurableFamily route ∧
      ∀ (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ) (h : History n)
        (profile : Profile n) (localProfile : Profile m) (policy : CutPolicy n) (tr : QueryHistory n)
        (B : Cost) (good : History m → Division m → Prop),
        Calls.ScaledPullback profile localProfile owner scale → policy.Legal profile →
        (∀ localPolicy, localPolicy.Legal localProfile →
          CertifiedAt gap (family input) localProfile localPolicy History.empty QueryHistory.empty B good) →
        CertifiedAt gap (route (input,owner,scale,h)) profile policy h tr B fun H A =>
          ∃ localHistory localDivision, H = Calls.liftHistory scale owner h localHistory ∧
            A = Calls.relabel owner localDivision ∧ good localHistory localDivision := by
  obtain ⟨route,hRoute,hSpec⟩ := Calls.routed_family (n := n) family hm
  refine ⟨route,hRoute,?_⟩
  intro input owner scale h profile localProfile policy tr B good hs hp hchild
  obtain ⟨localPolicy,hl,_,hReplay,hLegal⟩ := hSpec input owner scale h profile localProfile policy tr hs hp
  obtain ⟨hL,hR,hT,hC,hGap⟩ := hchild localPolicy hl
  let r := route (input,owner,scale,h)
  let v := family input
  let phys := fun seed => r.runFrom profile policy seed (.running h tr 0)
  let localRun := fun seed => v.run localProfile localPolicy seed
  let lift := Calls.liftState scale owner h tr
  have hoff (s : RunState n) : Replay.offsetCursor 0 s = s := by
    cases s <;> simp [Replay.offsetCursor]
  have hr (seed : Seed) (t : ℕ) : phys seed t = lift (localRun seed t) := by
    have he : Replay.seedTail 0 seed = seed := by funext j; simp [Replay.seedTail]
    exact (hReplay seed 0 t).trans (by rw [he,hoff])
  have hq (seed : Seed) (t : ℕ) : (phys seed t).queryCount = tr.1 + (localRun seed t).queryCount := by
    rw [hr]
    exact queryCount_lifted owner scale h tr _
  have hcharge (seed : Seed) (t : ℕ) :
      Calls.PrefixCharge r profile policy seed (.running h tr 0) t =
        Calls.PrefixCharge v localProfile localPolicy seed (.running History.empty QueryHistory.empty 0) t := by
    change (↑((phys seed t).queryCount-tr.1 : ℕ) : Cost) = ↑((localRun seed t).queryCount-0 : ℕ)
    rw [hq,Nat.add_sub_cancel_left,Nat.sub_zero]
  refine ⟨hLegal hL 0,?_,?_,?_,?_⟩
  · intro seed t H A q ht
    change phys seed t = .returned H A q at ht
    rw [hr] at ht
    cases hs : localRun seed t with
    | running H' T d => rw [hs] at ht; cases ht
    | returned H' A' q' =>
      rw [hs] at ht
      obtain ⟨hH,hA,_⟩ := RunState.returned.inj ht
      exact ⟨H',A',hH.symm,hA.symm,hR seed t H' A' q' hs⟩
  · filter_upwards [hT] with seed ⟨t,H,A,q,ht⟩
    exact ⟨t,Calls.liftHistory scale owner h H,Calls.relabel owner A,tr.1+q,(hr seed t).trans (congrArg lift ht)⟩
  · unfold MeanCharge at hC ⊢
    exact (lintegral_congr (fun seed => iSup_congr fun t => hcharge seed t)).trans_le hC
  · intro seed t H T d ht
    change phys seed t = .running H T d at ht
    have he := (hr seed t).symm.trans ht
    cases hs : localRun seed t with
    | returned H' A q => rw [hs] at he; cases he
    | running H' T' d' =>
      obtain ⟨u,hu,hp⟩ := hGap seed t H' T' d' hs
      refine ⟨u,hu,?_⟩
      rcases hp with hPay | ⟨Hf,A,q,hf⟩
      · apply Or.inl
        have htCount : T.1 = tr.1 + T'.1 := by
          have hy := hq seed t
          rw [ht,hs] at hy
          exact hy
        change T.1 < (phys seed (t+u)).queryCount
        rw [htCount,hq]
        exact Nat.add_lt_add_left hPay _
      · exact Or.inr ⟨Calls.liftHistory scale owner h Hf,Calls.relabel owner A,tr.1+q,
          (hr seed (t+u)).trans (congrArg lift hf)⟩

theorem routedCertified {X : Type*} [MeasurableSpace X] {m : ℕ}
    (family : X → Protocol m) (hm : Calls.MeasurableFamily family) :
    ∃ route : Calls.RouteInput X m n → Protocol n, Calls.MeasurableFamily route ∧
      ∀ (input : X) (owner : Agent m → Agent n) (scale : Agent n → ℝ) (h : History n)
        (profile : Profile n) (localProfile : Profile m) (policy : CutPolicy n) (tr : QueryHistory n)
        (B : Cost) (good : History m → Division m → Prop),
        Calls.ScaledPullback profile localProfile owner scale → policy.Legal profile →
        (∀ localPolicy, localPolicy.Legal localProfile →
          Certified (family input) localProfile localPolicy History.empty QueryHistory.empty B good) →
        Certified (route (input,owner,scale,h)) profile policy h tr B fun H A =>
          ∃ localHistory localDivision, H = Calls.liftHistory scale owner h localHistory ∧
            A = Calls.relabel owner localDivision ∧ good localHistory localDivision :=
  routedCertifiedAt 4 family hm

end FairDivision.Cake.FiniteCalls
