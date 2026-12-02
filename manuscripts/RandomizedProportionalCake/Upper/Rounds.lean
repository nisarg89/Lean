import RandomizedProportionalCake.Upper.RoundAcceptance
import RandomizedProportionalCake.Upper.RoundRealization
import FairDivision.Cake.Protocol.PhaseCost

set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1600000
noncomputable section

namespace RandomizedProportionalCake.Upper.Rounds.Loop

open FairDivision.Cake

open MeasureTheory

variable {k : ℕ} {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]

abbrev Arm (k : ℕ) (X : Type*) := History k ⊕ (X × History k)

structure Inputs (k : ℕ) (W X : Type*) [MeasurableSpace W] [MeasurableSpace X] where
  trial : W × History k → Protocol k
  trial_measurable : Calls.MeasurableFamily trial
  accept : (W × History k) × History k → Unit ⊕ X
  accept_measurable : Measurable accept
  realize : X × History k → Protocol k
  realize_measurable : Calls.MeasurableFamily realize
  agent : Agent k

structure Driver (k : ℕ) (W X : Type*) [MeasurableSpace W] [MeasurableSpace X] where
  protocol : W × History k → Protocol k
  protocol_measurable : Calls.MeasurableFamily protocol
  observe : (W × History k) × History k → Arm k X
  observe_measurable : Measurable observe

def packet {k : ℕ} (s : RunState k) : History k :=
  match s with
  | .running h _ _ | .returned h _ _ => h

def relay (i : Agent k) : Step k → Step k
  | .inr (.inr _) => .inl (.inl (i,0,0))
  | s => s

def padHistory (i : Agent k) (H : History k) := H.push (.inl (FiniteCalls.padding i))
def padQueries (i : Agent k) (Q : QueryHistory k) := Q.push (.inl (FiniteCalls.padding i))

def tailProtocol (P : Inputs k W X) (D : Driver k W X) (w : W) (h H : History k) : Protocol k :=
  let start := padHistory P.agent H
  (P.accept ((w,h),H)).elim (fun _ => D.protocol (w,start)) (fun x => P.realize (x,start))

def tailArm (P : Inputs k W X) (D : Driver k W X) (w : W) (h H H' : History k) : Arm k X :=
  let start := padHistory P.agent H
  (P.accept ((w,h),H)).elim (fun _ => D.observe ((w,start),H')) (fun x => .inr (x,start))

private abbrev State (k : ℕ) (W X : Type*) := W × Arm k X × History k

private def enter {k : ℕ} {X : Type*} (h : History k) : Unit ⊕ X → Arm k X :=
  Sum.elim (fun _ => .inl h) (fun x => .inr (x,h))

private theorem measurable_enter {k : ℕ} {X : Type*} [MeasurableSpace X] :
    Measurable (fun z : History k × (Unit ⊕ X) => enter z.1 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp measurable_fst
  · exact measurable_inr.comp measurable_swap

private def returnTag : Step k → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem measurable_returnTag : Measurable (@returnTag k) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private def stepTrial (P : Inputs k W X) (w : W) (entry h : History k) (e : Event k) : Arm k X :=
  if returnTag ((P.trial (w,entry)).next h) = true then
    enter (h.push e) (P.accept ((w,entry),h))
  else .inl entry

private theorem measurable_stepTrial (P : Inputs k W X) :
    Measurable (fun z : ((W × History k) × History k) × Event k =>
      stepTrial P z.1.1.1 z.1.1.2 z.1.2 z.2) :=
  Measurable.ite
    (((measurable_returnTag.comp P.trial_measurable).comp measurable_fst)
      (measurableSet_singleton true))
    (measurable_enter.comp ((Replay.measurable_historyPush.comp
      (measurable_fst.snd.prodMk measurable_snd)).prodMk
        (P.accept_measurable.comp measurable_fst)))
    (measurable_inl.comp measurable_fst.fst.snd)

private def receive (P : Inputs k W X) (z : State k W X × Event k) : State k W X :=
  let w := z.1.1
  let h := z.1.2.2
  let a := z.1.2.1.elim (fun entry => stepTrial P w entry h z.2) Sum.inr
  (w,a,h.push z.2)

private theorem measurable_receive (P : Inputs k W X) : Measurable (receive P) := by
  let f : ((W × History k) × Event k) × Arm k X → State k W X :=
    fun z => receive P ((z.1.1.1,z.2,z.1.1.2),z.1.2)
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · have hx : Measurable (fun z : ((W × History k) × Event k) × History k =>
          (((z.1.1.1,z.2),z.1.1.2),z.1.2)) :=
        ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk
          measurable_fst.fst.snd).prodMk measurable_fst.snd
      let Y := ((W × History k) × Event k) × History k
      have hArm : Measurable (fun z : Y => stepTrial P z.1.1.1 z.2 z.1.1.2 z.1.2) :=
        (measurable_stepTrial P).comp hx
      have hPush : Measurable (fun z : Y => z.1.1.2.push z.1.2) :=
        Replay.measurable_historyPush.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
      exact measurable_fst.fst.fst.prodMk (hArm.prodMk hPush)
    · exact measurable_fst.fst.fst.prodMk
        ((measurable_inr.comp measurable_snd).prodMk
          (Replay.measurable_historyPush.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)))
  exact hf.comp (((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd).prodMk
    measurable_fst.snd.fst)

private theorem measurable_relay (i : Agent k) : Measurable (relay i) :=
  measurable_inl.sumElim ((measurable_inr.comp measurable_inl).sumElim measurable_const)

private def emit (P : Inputs k W X) (s : State k W X) : Step k :=
  s.2.1.elim
    (fun h => relay P.agent ((P.trial (s.1,h)).next s.2.2))
    (fun z => (P.realize z).next s.2.2)

private theorem measurable_emit (P : Inputs k W X) : Measurable (emit P) := by
  let f : (W × History k) × Arm k X → Step k := fun z => emit P (z.1.1,z.2,z.1.2)
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · exact (measurable_relay P.agent).comp (P.trial_measurable.comp
        ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
    · exact P.realize_measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  exact hf.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

private def init (w : W) (h : History k) : State k W X := (w,.inl h,h)

private def state (P : Inputs k W X) (w : W) (entry h : History k) : State k W X :=
  Calls.scan (receive P) entry.1 (init w entry) h

private theorem measurable_state (P : Inputs k W X) :
    Measurable (fun z : (W × History k) × History k => state P z.1.1 z.1.2 z.2) := by
  have hLen : Measurable (fun h : History k => h.1) := by
    apply Measurable.of_comap_le
    apply le_iInf
    intro m
    apply MeasurableSpace.comap_le_iff_le_map.2
    exact (show Measurable (fun _ : Fin m → Event k => m) from measurable_const)
  have hi : Measurable (fun z : W × History k => init (X := X) z.1 z.2) :=
    measurable_fst.prodMk ((measurable_inl.comp measurable_snd).prodMk measurable_snd)
  exact (Calls.measurable_scan (receive P) (measurable_receive P)).comp
    ((((hLen.comp measurable_fst.snd).prodMk (hi.comp measurable_fst))).prodMk measurable_snd)

private def makeDriver (P : Inputs k W X) : Driver k W X where
  protocol z := ⟨fun h => emit P (state P z.1 z.2 h),
    (measurable_emit P).comp ((measurable_state P).comp (measurable_const.prodMk measurable_id))⟩
  protocol_measurable := (measurable_emit P).comp (measurable_state P)
  observe z := (state P z.1.1 z.1.2 z.2).2.1
  observe_measurable := (measurable_state P).snd.fst

private theorem state_at_entry (P : Inputs k W X) (w : W) (h : History k) :
    state P w h h = init w h := Calls.scan_of_le _ _ _ _ le_rfl

private theorem state_push (P : Inputs k W X) (w : W) (entry h : History k) (e : Event k)
    (hlen : entry.1 ≤ h.1) :
    state P w entry (h.push e) = receive P (state P w entry h,e) :=
  Calls.scan_push _ _ _ _ _ hlen

private theorem runFrom_add (p : Protocol k) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (initial : RunState k) (s t : ℕ) :
    p.runFrom profile policy seed initial (s+t) =
      p.runFrom profile policy seed (p.runFrom profile policy seed initial s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change p.advance profile policy seed (p.runFrom profile policy seed initial (s+t)) = _
    rw [ih]
    rfl


private theorem head {P : Inputs k W X} {w : W} {profile : Profile k} {policy : CutPolicy k}
    {h : History k} {q : QueryHistory k} {seed : Seed}
    {t : ℕ} {H : History k} {Q : QueryHistory k} {d : ℕ}
    (hv : (P.trial (w,h)).runFrom profile policy seed (.running h q 0) t = .running H Q d) :
    ((makeDriver P).protocol (w,h)).runFrom profile policy seed (.running h q 0) t =
      .running H Q d ∧ state P w h H = (w,.inl h,H) ∧ h.1 ≤ H.1 := by
  induction t generalizing H Q d with
  | zero =>
    cases hv
    exact ⟨rfl,state_at_entry P w h,le_rfl⟩
  | succ t ih =>
    rw [Protocol.runFrom] at hv ⊢
    cases hPrev : (P.trial (w,h)).runFrom profile policy seed (.running h q 0) t with
    | returned h' D q' =>
      rw [hPrev] at hv
      cases hv
    | running h' q' d' =>
      obtain ⟨hGlobal,hState,hLen⟩ := ih hPrev
      rw [hPrev] at hv
      rw [hGlobal]
      have he : ((makeDriver P).protocol (w,h)).next h' = relay P.agent ((P.trial (w,h)).next h') := by
        change emit P (state P w h h') = _
        rw [hState]
        rfl
      rcases hCmd : (P.trial (w,h)).next h' with (req|req)|(draw|D)
      · have hg : ((makeDriver P).protocol (w,h)).advance profile policy seed (.running h' q' d') =
            .running H Q d := by simpa only [Protocol.advance,he,hCmd,relay] using hv
        simp only [Protocol.advance,hCmd] at hv
        cases hv
        refine ⟨hg,?_,hLen.trans (Nat.le_succ _)⟩
        rw [state_push _ _ _ _ _ hLen,hState]
        simp [receive,stepTrial,hCmd,returnTag]
      · have hg : ((makeDriver P).protocol (w,h)).advance profile policy seed (.running h' q' d') =
            .running H Q d := by simpa only [Protocol.advance,he,hCmd,relay] using hv
        simp only [Protocol.advance,hCmd] at hv
        cases hv
        refine ⟨hg,?_,hLen.trans (Nat.le_succ _)⟩
        rw [state_push _ _ _ _ _ hLen,hState]
        simp [receive,stepTrial,hCmd,returnTag]
      · cases draw
        have hg : ((makeDriver P).protocol (w,h)).advance profile policy seed (.running h' q' d') =
            .running H Q d := by simpa only [Protocol.advance,he,hCmd,relay] using hv
        simp only [Protocol.advance,hCmd] at hv
        cases hv
        refine ⟨hg,?_,hLen.trans (Nat.le_succ _)⟩
        rw [state_push _ _ _ _ _ hLen,hState]
        simp [receive,stepTrial,hCmd,returnTag]
      · simp [Protocol.advance,hCmd] at hv

private def tailState (P : Inputs k W X) (w : W) (h H H' : History k) : State k W X :=
  let start := padHistory P.agent H
  (P.accept ((w,h),H)).elim
    (fun _ => state P w start H') (fun x => (w,.inr (x,start),H'))

private theorem tail_base (P : Inputs k W X) (w : W) (h H : History k) :
    tailState P w h H (padHistory P.agent H) =
      (w,enter (padHistory P.agent H) (P.accept ((w,h),H)),padHistory P.agent H) := by
  cases hv : P.accept ((w,h),H) <;> simp [tailState,hv,enter,init,state_at_entry]

private theorem tail_next (P : Inputs k W X) (w : W) (h H H' : History k) :
    (tailProtocol P (makeDriver P) w h H).next H' = emit P (tailState P w h H H') := by
  cases hv : P.accept ((w,h),H) <;> simp [tailProtocol,tailState,hv,makeDriver,emit]

private theorem tail_observe (P : Inputs k W X) (w : W) (h H H' : History k) :
    (tailState P w h H H').2.1 = tailArm P (makeDriver P) w h H H' := by
  cases hv : P.accept ((w,h),H) <;> simp [tailArm,tailState,hv,makeDriver]

private theorem tail_push (P : Inputs k W X) (w : W) (h H H' : History k) (e : Event k)
    (hlen : (padHistory P.agent H).1 ≤ H'.1) :
    tailState P w h H (H'.push e) = receive P (tailState P w h H H',e) := by
  cases hv : P.accept ((w,h),H)
  · simp only [tailState,hv,Sum.elim_inl]
    exact state_push _ _ _ _ _ hlen
  · simp [tailState,hv,receive]

private theorem tail {P : Inputs k W X} {w : W} {profile : Profile k} {policy : CutPolicy k}
    {h : History k} {q : QueryHistory k} {seed : Seed} {t : ℕ} {H : History k}
    {Q : QueryHistory k} {d : ℕ} {A : Division k}
    (hv : (P.trial (w,h)).runFrom profile policy seed (.running h q 0) t = .running H Q d)
    (hvNext : (P.trial (w,h)).next H = .inr (.inr A)) :
    ∀ u, let D := makeDriver P
      let s := (tailProtocol P D w h H).runFrom profile policy seed
                 (.running (padHistory P.agent H) (padQueries P.agent Q) d) u
      (D.protocol (w,h)).runFrom profile policy seed (.running h q 0) (t+1+u) = s ∧
        state P w h (packet s) = tailState P w h H (packet s) ∧
        (padHistory P.agent H).1 ≤ (packet s).1 := by
  intro u
  let D := makeDriver P
  let r := D.protocol (w,h)
  let r' := tailProtocol P D w h H
  let init' := RunState.running (padHistory P.agent H) (padQueries P.agent Q) d
  change r.runFrom profile policy seed (.running h q 0) (t+1+u) =
      r'.runFrom profile policy seed init' u ∧ _ ∧ _
  rw [runFrom_add]
  obtain ⟨hr,hs,hlen⟩ := head hv
  have hAt : r.runFrom profile policy seed (.running h q 0) (t+1) = init' := by
    rw [Protocol.runFrom,hr]
    have he : r.next H = .inl (.inl (P.agent,0,0)) := by
      change emit P (state P w h H) = _
      rw [hs]
      exact congrArg (relay P.agent) hvNext
    simp only [Protocol.advance,he,CakeMeasure.eval_self]
    rfl
  rw [hAt]
  induction u with
  | zero =>
    refine ⟨rfl,?_,le_rfl⟩
    change state P w h (padHistory P.agent H) = tailState P w h H (padHistory P.agent H)
    rw [tail_base]
    unfold padHistory
    rw [state_push _ _ _ _ _ hlen,hs]
    simp [receive,stepTrial,hvNext,returnTag]
  | succ u ih =>
    obtain ⟨hrun,hstate,hsize⟩ := ih
    simp only [Protocol.runFrom,hrun]
    cases h_local : r'.runFrom profile policy seed init' u with
    | returned h' D' c =>
      rw [h_local] at hstate hsize
      exact ⟨rfl,hstate,hsize⟩
    | running h' q' d' =>
      rw [h_local] at hstate hsize
      change state P w h h' = tailState P w h H h' at hstate
      change (padHistory P.agent H).1 ≤ h'.1 at hsize
      have hnext : r.next h' = r'.next h' := by
        change emit P (state P w h h') = _
        rw [hstate,tail_next P w h H h']
      have hlen0 : h.1 ≤ h'.1 := hlen.trans ((Nat.le_succ H.1).trans hsize)
      have hPush (e : Event k) :
          state P w h (h'.push e) = tailState P w h H (h'.push e) ∧
            (padHistory P.agent H).1 ≤ (h'.push e).1 := by
        rw [state_push _ _ _ _ _ hlen0,tail_push _ _ _ _ _ _ hsize,hstate]
        exact ⟨rfl,hsize.trans (Nat.le_succ _)⟩
      change r.advance profile policy seed (.running h' q' d') =
          r'.advance profile policy seed (.running h' q' d') ∧
        state P w h (packet (r'.advance profile policy seed (.running h' q' d'))) =
          tailState P w h H (packet (r'.advance profile policy seed (.running h' q' d'))) ∧
        (padHistory P.agent H).1 ≤ (packet (r'.advance profile policy seed (.running h' q' d'))).1
      rcases hcmd : r'.next h' with (req|req)|(draw|output)
      · simp only [Protocol.advance,hnext,hcmd,packet]
        exact ⟨trivial,(hPush _).1,(hPush _).2⟩
      · simp only [Protocol.advance,hnext,hcmd,packet]
        exact ⟨trivial,(hPush _).1,(hPush _).2⟩
      · cases draw
        simp only [Protocol.advance,hnext,hcmd,packet]
        exact ⟨trivial,(hPush _).1,(hPush _).2⟩
      · simp only [Protocol.advance,hnext,hcmd,packet]
        exact ⟨trivial,hstate,hsize⟩

abbrev Agrees (P : Inputs k W X) (D : Driver k W X) : Prop :=
    ∀ (w : W) (profile : Profile k) (policy : CutPolicy k) (h : History k) (q : QueryHistory k),
      let entry := RunState.running h q 0
      let r := D.protocol (w,h)
      let v := P.trial (w,h)
      (∀ seed t H Q d, v.runFrom profile policy seed entry t = .running H Q d →
        r.runFrom profile policy seed entry t = .running H Q d ∧
        D.observe ((w,h),H) = .inl h ∧ r.next H = relay P.agent (v.next H)) ∧
      ∀ seed t H Q d A, v.runFrom profile policy seed entry t = .running H Q d →
        v.next H = .inr (.inr A) →
        ∀ u, let s := (tailProtocol P D w h H).runFrom profile policy (Replay.seedTail d seed)
                        (.running (padHistory P.agent H) (padQueries P.agent Q) 0) u
          r.runFrom profile policy seed entry (t+1+u) = Replay.offsetCursor d s ∧
            D.observe ((w,h),packet s) = tailArm P D w h H (packet s) ∧
            r.next (packet s) = (tailProtocol P D w h H).next (packet s)

/-- The paid transition from a bounded trial retains the public prefix and advances the scanner. -/
theorem compile (P : Inputs k W X) : ∃ D : Driver k W X,
    Agrees P D := by
  refine ⟨makeDriver P,?_⟩
  intro w profile policy h q
  constructor
  · intro seed t H Q d hr
    have ⟨hv,hs,_⟩ := head hr
    refine ⟨hv,?_,?_⟩
    · exact congrArg (fun s : State k W X => s.2.1) hs
    · change emit P (state P w h H) = _
      rw [hs]
      rfl
  · intro seed t H Q d A hr hNext u
    let rest := tailProtocol P (makeDriver P) w h H
    let s := rest.runFrom profile policy (Replay.seedTail d seed)
      (.running (padHistory P.agent H) (padQueries P.agent Q) 0) u
    change ((makeDriver P).protocol (w,h)).runFrom profile policy seed
      (.running h q 0) (t+1+u) = Replay.offsetCursor d s ∧ _ ∧ _
    have hTail := tail hr hNext u
    have hf : rest.runFrom profile policy seed (.running (padHistory P.agent H) (padQueries P.agent Q) d) u
        = Replay.offsetCursor d s := by
      simpa only [Replay.offsetCursor,Nat.add_zero] using Replay.runFrom_seedTail rest profile policy seed
        (.running (padHistory P.agent H) (padQueries P.agent Q) 0) d u
    have ha : packet (Replay.offsetCursor d s) = packet s := by cases s <;> rfl
    change _ = rest.runFrom profile policy seed _ u ∧
      state P w h (packet (rest.runFrom profile policy seed _ u)) =
        tailState P w h H (packet (rest.runFrom profile policy seed _ u)) ∧ _ at hTail
    rw [hf,ha] at hTail
    refine ⟨hTail.1,?_,?_⟩
    · change (state P w h (packet s)).2.1 = _
      rw [hTail.2.1,tail_observe P w h H (packet s)]
    · change emit P (state P w h (packet s)) = rest.next (packet s)
      rw [hTail.2.1,tail_next P w h H (packet s)]

end RandomizedProportionalCake.Upper.Rounds.Loop

namespace RandomizedProportionalCake.Upper.Rounds

open FairDivision.Cake
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
open Parameters (RoundParameters)
open RoundAcceptance (TrialInput TrialFamily)
open Rounding (Amounts partials)
open TrialTest (WeightsValid)

structure Family (k : ℕ) where
  protocol : TrialInput k × History k → Protocol k
  measurable_next : Calls.MeasurableFamily protocol
  amounts : (TrialInput k × History k) × History k → Amounts k
  measurable_amounts : Measurable amounts

def Correct {k : ℕ} (p : RoundParameters) (kind : Kind) (w y : Amounts k) (profile : Profile k)
    (intervalCap : ℕ) (H : History k) (D : Division k) : Prop :=
  D.Complete ∧ D.1 ≤ intervalCap*k ∧ D.BoundariesFromCuts H ∧ (∑ i, y i) = p.γ ∧
  (∀ i, 0 ≤ y i ∧ y i ≤ w i) ∧ (partials w y).card ≤ 6*(p.cells k+1) ∧
  (∀ i ∈ partials w y, y i ≤ 5*w i/8) ∧
  ∀ i, match kind with
    | .cake => y i ≤ p.γ * (profile i).measure.real (D.piece i)
    | .burntCake => p.γ * (profile i).measure.real (D.piece i) ≤ y i

def Available (p : RoundParameters) (kind : Kind) : Prop :=
  ∃ queryCap intervalCap : ℕ, ∀ k, 2*p.g ≤ k → ∃ (F : Family k) (gap : ℕ),
    ∀ (x : TrialInput k), WeightsValid x.1 x.2 →
      ∀ (profile : Profile k) (policy : CutPolicy k),
        (∀ i, (profile i).total = 1) → policy.Legal profile → ∀ h qh,
          FiniteCalls.CertifiedAt gap (F.protocol (x,h)) profile policy h qh
            ((queryCap*k : ℕ) : ℝ≥0∞)
            (fun H D => Correct p kind x.1 (F.amounts ((x,h),H)) profile intervalCap H D)


section
variable {k : ℕ}

private def returnTag : Step k → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem measurable_returnTag : Measurable (@returnTag k) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private def atReturn (v : Protocol k) : RunState k → Bool
  | .running H _ _ => returnTag (v.next H)
  | .returned _ _ _ => false

private def stopSet (v : Protocol k) : Set (RunState k) :=
  {s | atReturn v s = true}

private theorem measurable_stopSet (v : Protocol k) : MeasurableSet (stopSet v) := by
  have hm : Measurable (fun z : Replay.StateCode k =>
      z.elim (fun r => returnTag (v.next r.1)) (fun _ => false)) :=
    ((measurable_returnTag).comp (v.measurable_next.comp measurable_fst)).sumElim measurable_const
  have he : atReturn v = (fun z : Replay.StateCode k =>
      z.elim (fun r => returnTag (v.next r.1)) (fun _ => false)) ∘ Replay.stateCode := by
    funext s
    cases s <;> rfl
  exact (he ▸ hm.comp (comap_measurable _)) (measurableSet_singleton true)

private theorem stop_iff (v : Protocol k) (H : History k) (Q : QueryHistory k) (d : ℕ) :
    (.running H Q d : RunState k) ∈ stopSet v ↔ ∃ D, v.next H = .inr (.inr D) := by
  cases hc : v.next H with
  | inl q => simp [stopSet,atReturn,returnTag,hc]
  | inr a => cases a <;> simp [stopSet,atReturn,returnTag,hc]

private theorem before_return (v : Protocol k) (profile : Profile k) (policy : CutPolicy k)
    (seed : Seed) (h : History k) (q : QueryHistory k) (N : ℕ)
    (H : History k) (A : Division k) (c : ℕ)
    (hs : v.runFrom profile policy seed (.running h q 0) N = .returned H A c) :
    ∃ t < N, ∃ Q d,
      v.runFrom profile policy seed (.running h q 0) t = .running H Q d ∧
        v.next H = .inr (.inr A) ∧ Q.1 = c := by
  induction N with
  | zero => cases hs
  | succ N ih =>
    rw [Protocol.runFrom] at hs
    cases he : v.runFrom profile policy seed (.running h q 0) N with
    | returned H' A' c' =>
      rw [he] at hs
      change RunState.returned H' A' c' = _ at hs
      cases hs
      obtain ⟨t,ht,Q,d,hr,hR,hQ⟩ := ih he
      exact ⟨t,ht.trans (Nat.lt_succ_self _),Q,d,hr,hR,hQ⟩
    | running H' Q d =>
      rw [he] at hs
      rcases hc : v.next H' with (ev|cu)|(dr|out)
      · simp [Protocol.advance,hc] at hs
      · simp [Protocol.advance,hc] at hs
      · cases dr
        simp [Protocol.advance,hc] at hs
      · simp only [Protocol.advance,hc] at hs
        cases hs
        exact ⟨N,Nat.lt_succ_self _,Q,d,he,hc,rfl⟩

private def phase (v : Protocol k) (profile : Profile k) (policy : CutPolicy k)
    (h : History k) (q : QueryHistory k) (N : ℕ) : Replay.PhaseCursor k :=
  ⟨v,profile,policy,.running h q 0,N,stopSet v⟩

private theorem phase_stops (v : Protocol k) (profile : Profile k) (policy : CutPolicy k)
    (h : History k) (q : QueryHistory k) (N : ℕ) (seed : Seed)
    (hR : ∃ H A c, v.runFrom profile policy seed (.running h q 0) N = .returned H A c) :
    let ph := phase v profile policy h q N
    ∃ H Q d A, (ph.checkpoint seed).2 = .running H Q d ∧
      ph.checkpointTime seed < N ∧ v.next H = .inr (.inr A) ∧
      v.runFrom profile policy seed (.running h q 0) N = .returned H A Q.1 := by
  obtain ⟨H,A,c,hR⟩ := hR
  obtain ⟨t,ht,Q,d,hRun,hCmd,he⟩ := before_return v profile policy seed h q N H A c hR
  let ph := phase v profile policy h q N
  have hs := ph.checkpointTime_spec seed
  have hHit : ph.stage seed t ∈ ph.hit := by
    change v.runFrom profile policy seed (.running h q 0) t ∈ stopSet v
    rw [hRun]
    exact (stop_iff v H Q d).2 ⟨A,hCmd⟩
  have hle : ph.checkpointTime seed ≤ t := le_of_not_gt fun hn => (hs.2.2 t hn) hHit
  have hLT := hle.trans_lt ht
  have hh : (ph.checkpoint seed).2 ∈ ph.hit := hs.2.1.resolve_left hLT.ne
  cases hc : (ph.checkpoint seed).2 with
  | returned H' A' c' =>
    rw [hc] at hh
    change false = true at hh
    cases hh
  | running H' Q' d' =>
    rw [hc] at hh
    obtain ⟨A',hCmd'⟩ := (stop_iff v H' Q' d').1 hh
    have after :
        v.runFrom profile policy seed (.running h q 0) (ph.checkpointTime seed+1) =
          .returned H' A' Q'.1 := by
      rw [Protocol.runFrom]
      change v.advance profile policy seed (ph.checkpoint seed).2 = _
      rw [hc,Protocol.advance,hCmd']
    exact ⟨H',Q',d',A',hc,hLT,hCmd',
      Replay.runFrom_return_absorbing _ _ _ _ _ after hLT⟩

private theorem phase_before (v : Protocol k) (profile : Profile k) (policy : CutPolicy k)
    (h : History k) (q : QueryHistory k) (N : ℕ) (seed : Seed)
    (hR : ∃ H A c, v.runFrom profile policy seed (.running h q 0) N = .returned H A c)
    {t : ℕ} (ht : t ≤ (phase v profile policy h q N).checkpointTime seed) :
    ∃ H Q d, v.runFrom profile policy seed (.running h q 0) t = .running H Q d := by
  let ph := phase v profile policy h q N
  obtain ⟨H,Q,d,A,hc,_,_,_⟩ := phase_stops v profile policy h q N seed hR
  cases he : v.runFrom profile policy seed (.running h q 0) t
  · exact ⟨_,_,_,rfl⟩
  · have hh := Replay.runFrom_return_absorbing _ _ _ _ _ he ht
    change (ph.checkpoint seed).2 = _ at hh
    rw [hc] at hh
    cases hh


end

private abbrev W (k : ℕ) := TrialInput k
private abbrev X (p : RoundParameters) (k : ℕ) := RoundRealization.Input k (p.cells k)
private abbrev Trial (p : RoundParameters) (k : ℕ) := TrialFamily k (p.cells k)
private abbrev Real (p : RoundParameters) (k : ℕ) := RoundRealization.Family k (p.cells k)
private abbrev Entry (k : ℕ) := History k × QueryHistory k

private def pack {k b : ℕ} (w : W k) (a : RoundAcceptance.AcceptedFrame k b) :
    RoundRealization.Input k b :=
  ((w.2,w.1,a.2),a.1)

private theorem measurable_pack {k b : ℕ} :
    Measurable (fun z : W k × RoundAcceptance.AcceptedFrame k b => pack z.1 z.2) :=
  (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst

private def readAccept {k b : ℕ} (T : TrialFamily k b) (z : (W k × History k) × History k) :
    Unit ⊕ RoundRealization.Input k b :=
  (T.decode z).map id (pack z.1.1)

private theorem measurable_readAccept {k b : ℕ} (T : TrialFamily k b) :
    Measurable (readAccept T) := by
  let f : W k × (Unit ⊕ RoundAcceptance.AcceptedFrame k b) → Unit ⊕ RoundRealization.Input k b :=
    fun z => z.2.map id (pack z.1)
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · exact measurable_inl.comp measurable_snd
    · exact measurable_inr.comp measurable_pack
  exact hf.comp (measurable_fst.fst.prodMk T.measurable_decode)

private def wire {p : RoundParameters} {k : ℕ} (T : Trial p k) (F : Real p k) (i : Agent k) :
    Loop.Inputs k (W k) (X p k) :=
  ⟨T.protocol,T.measurable_next,readAccept T,measurable_readAccept T,F.protocol,F.measurable_next,i⟩

private def realCertified (p : RoundParameters) (kind : Kind) {k : ℕ}
    (a c : ℕ) (F : Real p k) : Prop :=
  ∀ (x : X p k), WeightsValid x.1.2.1 x.1.1 →
    RoundAcceptance.TestValid p kind x.1.2.1 (RoundAcceptance.readRoster x.1.2.2.1)
      ⟨x.1.2.2.2.1,x.1.2.2.2.2⟩ →
    ∀ (profile : Profile k) (policy : CutPolicy k), policy.Legal profile →
      ∀ h qh, x.2.Valid → RoundRealization.FromCuts x.2 h → RoundRealization.Truth x profile →
      FiniteCalls.Certified (F.protocol (x,h)) profile policy h qh
        ((a*32^3*p.C₀*k : ℕ) : ℝ≥0∞) (RoundRealization.Provisional p kind x (F.amounts x) profile c)

private structure Setup (p : RoundParameters) (kind : Kind) (k : ℕ) where
  itsTrial : Trial p k
  realization : Real p k
  agent : Agent k
  trialCoef : ℕ
  realizeCoef : ℕ
  intervalCoef : ℕ
  driver : Loop.Driver k (W k) (X p k)
  agrees : Loop.Agrees (wire itsTrial realization agent) driver
  trial_certified : itsTrial.Certified p kind trialCoef
  realize_certified : realCertified p kind realizeCoef intervalCoef realization

private def Setup.inputs {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) :
    Loop.Inputs k (W k) (X p k) :=
  wire C.itsTrial C.realization C.agent

private def decodedAmounts {k b : ℕ} (F : RoundRealization.Family k b) :
    Loop.Arm k (RoundRealization.Input k b) → Amounts k :=
  Sum.elim (fun _ _ => 0) (fun z => F.amounts z.1)

private theorem measurable_decodedAmounts {k b : ℕ} (F : RoundRealization.Family k b) :
    Measurable (decodedAmounts F) :=
  measurable_const.sumElim (F.measurable_amounts.comp measurable_fst)

private def Setup.family {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) :
    Family k :=
  ⟨C.driver.protocol,C.driver.protocol_measurable,
    decodedAmounts C.realization ∘ C.driver.observe,
    (measurable_decodedAmounts C.realization).comp C.driver.observe_measurable⟩

private structure Execution (k : ℕ) where
  w : W k
  valid : WeightsValid w.1 w.2
  μ : Profile k
  normalized : ∀ i, (μ i).total = 1
  oracle : CutPolicy k
  legal : oracle.Legal μ

private def initial {k : ℕ} (e : Entry k) : RunState k := .running e.1 e.2 0

private def trialProto {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) : Protocol k := C.itsTrial.protocol (E.w,e.1)

private def wholeProto {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) : Protocol k := C.driver.protocol (E.w,e.1)

private def trialPhase {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) : Replay.PhaseCursor k :=
  phase (trialProto C E e) E.μ E.oracle e.1 e.2 C.itsTrial.steps

private def globalRun {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) : ℕ → RunState k :=
  (wholeProto C E e).runFrom E.μ E.oracle seed (initial e)

private def trialRun {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) : ℕ → RunState k :=
  (trialProto C E e).runFrom E.μ E.oracle seed (initial e)

private def trialSpec {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) :=
  C.trial_certified E.w E.valid E.μ E.normalized E.oracle E.legal e.1 e.2

private structure Stop {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) where
  H : History k
  Q : QueryHistory k
  d : ℕ
  cut : (trialPhase C E e |>.checkpoint seed).2 = .running H Q d
  cmd : (trialProto C E e).next H = .inr (.inr ⟨0,Fin.elim0⟩)
  ret : trialRun C E e seed C.itsTrial.steps = .returned H ⟨0,Fin.elim0⟩ Q.1
  positive : e.2.1 < Q.1
  charge : Q.1 ≤ e.2.1 + C.trialCoef*k
  fit : ∀ A, C.itsTrial.decode ((E.w,e.1),H) = .inr A →
    RoundAcceptance.FrameValid p kind E.w E.μ H A

private def reached {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) : Stop C E e seed := Classical.choice (by
  obtain ⟨hf,q,hfRun,hqL,hqR,hValid⟩ := (trialSpec C E e).2.2.1 seed
  obtain ⟨H,Q,d,A,hAt,hLT,hCmd,hReturn⟩ :=
    phase_stops (trialProto C E e) E.μ E.oracle e.1 e.2 C.itsTrial.steps seed ⟨hf,_,q,hfRun⟩
  have hEq : RunState.returned H A Q.1 = .returned hf ⟨0,Fin.elim0⟩ q :=
    hReturn.symm.trans hfRun
  cases hEq
  exact ⟨⟨_,Q,d,hAt,hCmd,hReturn,hqL,hqR,hValid⟩⟩)

private def Stop.time {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (_ : Stop C E e seed) : ℕ :=
  (trialPhase C E e).checkpointTime seed

private def Stop.suffix {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed) : Seed :=
  Replay.seedTail a.d seed

private def Stop.entry {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed) : Entry k :=
  (Loop.padHistory C.agent a.H,Loop.padQueries C.agent a.Q)

private def Stop.outcome {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed) : Unit ⊕ X p k :=
  C.inputs.accept ((E.w,e.1),a.H)

private def Stop.nextProto {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed) : Protocol k :=
  Loop.tailProtocol C.inputs C.driver E.w e.1 a.H

private theorem at_head {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) {t : ℕ}
    (ht : t ≤ (reached C E e seed).time) :
    ∃ H Q d, trialRun C E e seed t = .running H Q d ∧
      globalRun C E e seed t = .running H Q d ∧
      (wholeProto C E e).next H = Loop.relay C.agent ((trialProto C E e).next H) := by
  let a := reached C E e seed
  obtain ⟨H,Q,d,hs⟩ := phase_before (trialProto C E e) E.μ E.oracle e.1 e.2 C.itsTrial.steps
    seed ⟨a.H,_,a.Q.1,a.ret⟩ ht
  have h := (C.agrees E.w E.μ E.oracle e.1 e.2).1 seed t H Q d hs
  exact ⟨H,Q,d,hs,h.1,h.2.2⟩

private theorem after_head {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) (u : ℕ) :
    let a := reached C E e seed
    let s := a.nextProto.runFrom E.μ E.oracle a.suffix (initial a.entry) u
    globalRun C E e seed (a.time+1+u) = Replay.offsetCursor a.d s ∧
      C.driver.observe ((E.w,e.1),Loop.packet s) =
        Loop.tailArm C.inputs C.driver E.w e.1 a.H (Loop.packet s) ∧
      (wholeProto C E e).next (Loop.packet s) = a.nextProto.next (Loop.packet s) := by
  let a := reached C E e seed
  exact (C.agrees E.w E.μ E.oracle e.1 e.2).2 seed a.time a.H a.Q a.d ⟨0,Fin.elim0⟩
    a.cut a.cmd u

private theorem accepted_real {p : RoundParameters} {kind : Kind} {k : ℕ} {C : Setup p kind k}
    {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed)
    (x : X p k) (ha : a.outcome = .inr x) :
    FiniteCalls.Certified (C.realization.protocol (x,a.entry.1)) E.μ E.oracle a.entry.1 a.entry.2
      ((C.realizeCoef*32^3*p.C₀*k : ℕ) : ℝ≥0∞)
      (RoundRealization.Provisional p kind x (C.realization.amounts x) E.μ C.intervalCoef) ∧
      x.1.2.1 = E.w.1 := by
  change readAccept C.itsTrial ((E.w,e.1),a.H) = .inr x at ha
  cases h : C.itsTrial.decode ((E.w,e.1),a.H) with
  | inl v => simp [readAccept,h] at ha
  | inr A =>
    have hx : x = pack E.w A := by simpa [readAccept,h,eq_comm] using ha
    subst x
    obtain ⟨hG,hCut,hTruth,hV⟩ := a.fit A h
    refine ⟨C.realize_certified _ E.valid hV E.μ E.oracle E.legal a.entry.1 a.entry.2 hG ?_ hTruth,rfl⟩
    intro j hL hR
    obtain ⟨t,req,ht⟩ := hCut j hL hR
    exact ⟨t.succ,req,by simpa [Stop.entry,Loop.padHistory,History.push,Fin.cons_succ,pack] using ht⟩

private def totalGap {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℕ :=
  max C.itsTrial.gap 4

private def intervalLimit {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℕ :=
  1+C.intervalCoef*32^2*p.C₀

private theorem provisional_to_correct {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (x : X p k) (H : History k) (A : Division k)
    (hx : x.1.2.1 = E.w.1)
    (hA : RoundRealization.Provisional p kind x (C.realization.amounts x) E.μ C.intervalCoef H A) :
    Correct p kind E.w.1 (C.realization.amounts x) E.μ (intervalLimit C) H A := by
  obtain ⟨hComp,hCount,hSum,hBox,hPartial,hPartialSize,hCuts,hShares,_⟩ := hA
  have hcells : p.cells k ≤ k := Nat.div_le_self _ _
  have hSize : A.1 ≤ intervalLimit C*k := by
    rw [intervalLimit,add_mul,one_mul]
    exact hCount.trans (Nat.add_le_add_right hcells _)
  rw [hx] at hBox hPartial hPartialSize
  exact ⟨hComp,hSize,hCuts,hSum,hBox,hPartial,hPartialSize,hShares⟩

private def LegalCommand {k : ℕ} (μ : Profile k) (s : Step k) : Prop :=
  match s with
  | .inl (.inl q) => q.2.1 ≤ q.2.2
  | .inl (.inr q) => q.Feasible μ
  | .inr _ => True

private theorem relay_legal {k : ℕ} (μ : Profile k) (i : Agent k) (s : Step k) :
    LegalCommand μ s → LegalCommand μ (Loop.relay i s) := by
  rcases s with (e|c)|(d|A) <;> simp [LegalCommand,Loop.relay]

private def Progress {k : ℕ} (count : ℕ) (s : RunState k) : Prop :=
  count < s.queryCount ∨ ∃ H A q, s = .returned H A q

private theorem offset_count {k : ℕ} (d : ℕ) (s : RunState k) :
    (Replay.offsetCursor d s).queryCount = s.queryCount := by cases s <;> rfl

private theorem offset_progress {k : ℕ} (c d : ℕ) {s : RunState k} :
    Progress c s → Progress c (Replay.offsetCursor d s) := by
  rintro (h | ⟨H,A,q,rfl⟩)
  · exact Or.inl (by simpa only [offset_count] using h)
  · exact Or.inr ⟨_,_,_,rfl⟩

private def Stage {k : ℕ} (μ : Profile k) (next : History k → Step k)
    (run : ℕ → RunState k) (gap : ℕ) (output : History k → Division k → Prop) (t : ℕ) : Prop :=
  match run t with
  | .running H Q _ => LegalCommand μ (next H) ∧ ∃ u ≤ gap+1, Progress Q.1 (run (t+u))
  | .returned H A _ => output H A

private def outputAt {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (H : History k) (A : Division k) : Prop :=
  Correct p kind E.w.1 (C.family.amounts ((E.w,e.1),H)) E.μ (intervalLimit C) H A

private theorem progress_in_trial {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) (seed : Seed)
    (t : ℕ) (H : History k) (Q : QueryHistory k) (d : ℕ)
    (hr : trialRun C E e seed t = .running H Q d)
    (ht : t ≤ (reached C E e seed).time) :
    ∃ u ≤ totalGap C + 1, Progress Q.1 (globalRun C E e seed (t+u)) := by
  let a := reached C E e seed
  change t ≤ a.time at ht
  obtain ⟨u,hu,hP⟩ := (trialSpec C E e).2.1 seed t H Q d hr
  have htotal : C.itsTrial.gap+1 ≤ totalGap C+1 :=
    Nat.succ_le_succ (le_max_left _ _)
  by_cases hb : t+u ≤ a.time
  · obtain ⟨H',Q',d',hHead,hGlobal,_⟩ := at_head C E e seed hb
    refine ⟨u,hu.trans htotal,Or.inl ?_⟩
    rw [hGlobal]
    change Q.1 < Q'.1
    rcases hP with hPaid | ⟨hf,A,q,hRet⟩
    · change Q.1 < (trialRun C E e seed (t+u)).queryCount at hPaid
      simpa only [hHead,RunState.queryCount] using hPaid
    · change trialRun C E e seed (t+u) = _ at hRet
      rw [hHead] at hRet
      cases hRet
  · let v := a.time+1-t
    have he : t+v = a.time+1 := by omega
    have hV : v ≤ u := by omega
    have hBefore := Replay.monotone_queryCount_runFrom (trialProto C E e) E.μ E.oracle seed
      (initial e) ht
    change (trialRun C E e seed t).queryCount ≤
      (trialRun C E e seed a.time).queryCount at hBefore
    have hAt : trialRun C E e seed a.time = .running a.H a.Q a.d := a.cut
    rw [hr,hAt] at hBefore
    have hafter := (after_head C E e seed 0).1
    change globalRun C E e seed (a.time+1+0) = .running a.entry.1 a.entry.2 (a.d+0) at hafter
    refine ⟨v,hV.trans (hu.trans htotal),Or.inl ?_⟩
    rw [he,← Nat.add_zero (a.time+1),hafter]
    change Q.1 < a.Q.1+1
    exact Nat.lt_succ_of_le hBefore

private theorem qualitative {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (t : ℕ) : ∀ e seed,
    Stage E.μ (wholeProto C E e).next (globalRun C E e seed)
      (totalGap C) (outputAt C E e) t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro e seed
    let a := reached C E e seed
    by_cases ht : t ≤ a.time
    · obtain ⟨H,Q,d,hr,hRun,hNext⟩ := at_head C E e seed ht
      rw [Stage,hRun]
      exact ⟨hNext ▸ relay_legal E.μ C.agent _
        ((trialSpec C E e).1 seed t H Q d hr), progress_in_trial C E e seed t H Q d hr ht⟩
    let u := t-(a.time+1)
    have htEq : a.time+1+u = t := by omega
    have hu : u < t := by omega
    let S := a.nextProto.runFrom E.μ E.oracle a.suffix (initial a.entry)
    let tailGood : History k → Division k → Prop := fun H A =>
      Correct p kind E.w.1
        (decodedAmounts C.realization (Loop.tailArm C.inputs C.driver E.w e.1 a.H H))
        E.μ (intervalLimit C) H A
    have hstage : Stage E.μ a.nextProto.next S (totalGap C) tailGood u := by
      cases hO : a.outcome with
      | inl x =>
        have he : a.nextProto = wholeProto C E a.entry := by
          change C.inputs.accept ((E.w,e.1),a.H) = .inl x at hO
          simp only [Stop.nextProto,Loop.tailProtocol,hO,Sum.elim_inl]
          rfl
        have hf : tailGood = outputAt C E a.entry := by
          change C.inputs.accept ((E.w,e.1),a.H) = .inl x at hO
          funext H A
          simp only [tailGood,Loop.tailArm,hO,Sum.elim_inl]
          rfl
        have hRun : S = globalRun C E a.entry a.suffix := by unfold S globalRun; rw [he]
        rw [he,hf,hRun]
        exact ih u hu a.entry a.suffix
      | inr x =>
        obtain ⟨hCert,hw⟩ := accepted_real a x hO
        have hm : C.inputs.accept ((E.w,e.1),a.H) = .inr x := hO
        have he : a.nextProto = C.realization.protocol (x,a.entry.1) := by
          simp only [Stop.nextProto,Loop.tailProtocol,hm,Sum.elim_inr]
          rfl
        let r := C.realization.protocol (x,a.entry.1)
        let run := r.runFrom E.μ E.oracle a.suffix (initial a.entry)
        have hS : S = run := by unfold S run r; rw [he]
        rw [he,hS,Stage]
        cases hR : run u with
        | running H Q d =>
          have hlegal := hCert.1 a.suffix u H Q d hR
          obtain ⟨v,hv,hP⟩ := hCert.2.2.2.2 a.suffix u H Q d hR
          exact ⟨hlegal,v,hv.trans (Nat.succ_le_succ (le_max_right _ _)),hP⟩
        | returned H A q =>
          change tailGood H A
          simp only [tailGood,Loop.tailArm,hm,Sum.elim_inr,decodedAmounts]
          exact provisional_to_correct C E x H A hw (hCert.2.1 a.suffix u H A q hR)
    have hy := after_head C E e seed u
    change globalRun C E e seed (a.time+1+u) = Replay.offsetCursor a.d (S u) ∧ _ ∧ _ at hy
    rw [← htEq,Stage,hy.1,htEq]
    cases hS : S u with
    | running H Q d =>
      rw [Stage,hS] at hstage
      have hStep : (wholeProto C E e).next H = a.nextProto.next H := by
        have he := hy.2.2
        change (wholeProto C E e).next (Loop.packet (S u)) = a.nextProto.next (Loop.packet (S u)) at he
        rw [hS] at he
        exact he
      refine ⟨hStep ▸ hstage.1,?_⟩
      obtain ⟨v,hv,hP⟩ := hstage.2
      refine ⟨v,hv,?_⟩
      have hm : t+v = a.time+1+(u+v) := by omega
      rw [hm,(after_head C E e seed (u+v)).1]
      exact offset_progress Q.1 a.d hP
    | returned H A q =>
      rw [Stage,hS] at hstage
      have hSeen : C.driver.observe ((E.w,e.1),H) = Loop.tailArm C.inputs C.driver E.w e.1 a.H H := by
        have he := hy.2.1
        change C.driver.observe ((E.w,e.1),Loop.packet (S u)) =
          Loop.tailArm C.inputs C.driver E.w e.1 a.H (Loop.packet (S u)) at he
        rw [hS] at he
        exact he
      change outputAt C E e H A
      unfold outputAt Setup.family
      change Correct p kind E.w.1
        (decodedAmounts C.realization (C.driver.observe ((E.w,e.1),H))) E.μ (intervalLimit C) H A
      rw [hSeen]
      exact hstage

private abbrev Notice (k : ℕ) (Y : Type*) := Entry k × (Unit ⊕ Y)

private def observeStop {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (z : ℕ × RunState k) : Notice k (X p k) :=
  match z.2 with
  | .running H Q _ => ((Loop.padHistory C.agent H,Loop.padQueries C.agent Q),
      C.inputs.accept ((E.w,e.1),H))
  | .returned _ _ _ => (e,.inl ())

private theorem measurable_observeStop {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) : Measurable (observeStop C E e) := by
  let f : Replay.StateCode k → Notice k (X p k) := Sum.elim
    (fun z => ((Loop.padHistory C.agent z.1,Loop.padQueries C.agent z.2.1),
      C.inputs.accept ((E.w,e.1),z.1))) (fun _ => (e,.inl ()))
  have hH : Measurable (Loop.padHistory C.agent) :=
    Replay.measurable_historyPush.comp (measurable_id.prodMk measurable_const)
  have hQ : Measurable (Loop.padQueries C.agent) :=
    Replay.measurable_historyPush.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable f := by
    exact (((hH.comp measurable_fst).prodMk (hQ.comp measurable_snd.fst)).prodMk
      (C.inputs.accept_measurable.comp (measurable_const.prodMk measurable_fst))).sumElim measurable_const
  convert hf.comp ((comap_measurable (Replay.stateCode (n := k))).comp measurable_snd) using 1
  funext z
  rcases z with ⟨t,s⟩
  cases s <;> rfl

private theorem observe_reached {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) :
    let a := reached C E e seed
    observeStop C E e ((trialPhase C E e).checkpoint seed) = (a.entry,a.outcome) := by
  let a := reached C E e seed
  unfold observeStop
  rw [a.cut]
  rfl

private def continuation {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (z : Notice k (X p k)) : Protocol k :=
  z.2.elim (fun _ => wholeProto C E z.1) (fun x => C.realization.protocol (x,z.1.1))

private theorem measurable_continuation {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) : Calls.MeasurableFamily (continuation C E) := by
  let f : (Entry k × History k) × (Unit ⊕ X p k) → Step k :=
    fun z => (continuation C E (z.1.1,z.2)).next z.1.2
  have hf : Measurable f := by
    apply Replay.measurable_prod_sum
    · exact C.driver.protocol_measurable.comp
        ((measurable_const.prodMk measurable_fst.fst.fst).prodMk measurable_fst.snd)
    · exact C.realization.measurable_next.comp
        ((measurable_snd.prodMk measurable_fst.fst.fst).prodMk measurable_fst.snd)
  exact hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

private theorem continuation_reached {p : RoundParameters} {kind : Kind} {k : ℕ}
    {C : Setup p kind k} {E : Execution k} {e : Entry k} {seed : Seed} (a : Stop C E e seed) :
    continuation C E (a.entry,a.outcome) = a.nextProto := by
  rfl

private def charge {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) (t : ℕ) : ℝ≥0∞ :=
  Calls.PrefixCharge (wholeProto C E e) E.μ E.oracle seed (initial e) t

private def suffixCost {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (t : ℕ) (z : Notice k (X p k) × Seed) : ℝ≥0∞ :=
  Calls.PrefixCharge (continuation C E z.1) E.μ E.oracle z.2 (initial z.1.1) t

set_option maxHeartbeats 8000000 in
private theorem measurable_suffixCost {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (t : ℕ) :
    Measurable (suffixCost C E t) := by
  let A := Notice k (X p k)
  have hi : Measurable (@initial k) := by
    apply (measurable_comap_iff (g := @Replay.stateCode k)).2
    exact measurable_inl.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hs : Measurable (fun z : A × Seed => z.1.1) := measurable_fst.fst
  have hf : Measurable (fun z : A × Seed => ((z.1,initial z.1.1),z.2)) :=
    (measurable_fst.prodMk (hi.comp hs)).prodMk measurable_snd
  have h := Calls.measurable_prefixCharge (continuation C E) (measurable_continuation C E)
    E.μ E.oracle t
  exact h.comp hf

private theorem measurable_charge {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) (t : ℕ) :
    Measurable (fun seed => charge C E e seed t) := by
  have ha : Measurable (fun seed : Seed => (((),initial e),seed)) :=
    measurable_const.prodMk measurable_id
  exact (Calls.measurable_prefixCharge (fun _ : Unit => wholeProto C E e)
    ((wholeProto C E e).measurable_next.comp measurable_snd) E.μ E.oracle t).comp ha

private def trialBudget {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℝ≥0∞ :=
  (((C.trialCoef+1)*k : ℕ) : ℝ≥0∞)

private def applyBudget {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℝ≥0∞ :=
  ((C.realizeCoef*32^3*p.C₀*k : ℕ) : ℝ≥0∞)

private def budgetCoef {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℕ :=
  2*((C.trialCoef+1)+C.realizeCoef*32^3*p.C₀)

private def totalBudget {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) : ℝ≥0∞ :=
  ((budgetCoef C*k : ℕ) : ℝ≥0∞)

private theorem total_is_sum {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k) :
    totalBudget C = 2*(trialBudget C + applyBudget C) := by
  simp only [totalBudget,budgetCoef,trialBudget,applyBudget]
  push_cast
  ring

private theorem cursor_reached {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) (seed : Seed) :
    (trialPhase C E e).cursor seed = (reached C E e seed).d := by
  unfold Replay.PhaseCursor.cursor
  rw [(reached C E e seed).cut]
  rfl

private theorem pointwise_charge {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) (hk : 0 < k) (n : ℕ) (seed : Seed) :
    charge C E e seed (n+1) ≤ trialBudget C +
      (trialPhase C E e).postCost (observeStop C E e) (suffixCost C E n) seed := by
  let a := reached C E e seed
  let ph := trialPhase C E e
  have hBud : a.Q.1 + 1 ≤ e.2.1 + (C.trialCoef+1)*k := by
    calc
      _ ≤ e.2.1+C.trialCoef*k+1 := Nat.add_le_add_right a.charge 1
      _ ≤ _ := by rw [Nat.add_mul,one_mul]; omega
  by_cases ht : n+1 ≤ a.time
  · obtain ⟨H,Q,d,hr,hg,_⟩ := at_head C E e seed ht
    have hm := Replay.monotone_queryCount_runFrom (trialProto C E e) E.μ E.oracle seed (initial e) ht
    change (trialRun C E e seed (n+1)).queryCount ≤ (trialRun C E e seed a.time).queryCount at hm
    have hAt : trialRun C E e seed a.time = .running a.H a.Q a.d := a.cut
    rw [hr,hAt] at hm
    change (((globalRun C E e seed (n+1)).queryCount - e.2.1 : ℕ) : ℝ≥0∞) ≤ _
    rw [hg]
    have hNat : Q.1 - e.2.1 ≤ (C.trialCoef+1)*k := by
      change Q.1 ≤ a.Q.1 at hm
      omega
    have hEnn : ((Q.1 - e.2.1 : ℕ) : ℝ≥0∞) ≤ trialBudget C := by
      unfold trialBudget
      exact_mod_cast hNat
    exact hEnn.trans le_self_add
  · let u := n+1-(a.time+1)
    have hp : a.time+1+u = n+1 := by omega
    have hu : u ≤ n := by omega
    have hRun := (after_head C E e seed u).1
    let rest := a.nextProto.runFrom E.μ E.oracle a.suffix (initial a.entry)
    change globalRun C E e seed (a.time+1+u) = Replay.offsetCursor a.d (rest u) at hRun
    have hMono := Replay.monotone_queryCount_runFrom a.nextProto E.μ E.oracle a.suffix (initial a.entry) hu
    change (rest u).queryCount ≤ (rest n).queryCount at hMono
    have hQ : a.entry.2.1 = a.Q.1+1 := rfl
    have hArith : (rest u).queryCount - e.2.1 ≤
        (C.trialCoef+1)*k + ((rest n).queryCount - a.entry.2.1) := by omega
    unfold Replay.PhaseCursor.postCost
    rw [observe_reached,cursor_reached]
    change (((globalRun C E e seed (n+1)).queryCount - e.2.1 : ℕ) : ℝ≥0∞) ≤
      trialBudget C + suffixCost C E n ((a.entry,a.outcome),a.suffix)
    rw [← hp,hRun,offset_count]
    unfold suffixCost
    rw [continuation_reached a]
    unfold trialBudget Calls.PrefixCharge
    exact_mod_cast hArith

private instance seedProbability : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

private def rejecting {k : ℕ} {Y : Type*} (z : Notice k Y) : Bool :=
  z.2.elim (fun _ => true) (fun _ => false)

private def rejectSet (k : ℕ) (Y : Type*) : Set (Notice k Y) :=
  {z | rejecting z = true}

private theorem measurable_rejectSet {k : ℕ} {Y : Type*} [MeasurableSpace Y] :
    MeasurableSet (rejectSet k Y) :=
  ((measurable_const.sumElim measurable_const).comp measurable_snd) (measurableSet_singleton true)

private theorem reject_event {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) :
    ((observeStop C E e ∘ (trialPhase C E e).checkpoint) ⁻¹' rejectSet k (X p k)) =
       (C.itsTrial.acceptedTapes E.w E.μ E.oracle e.1 e.2)ᶜ := by
  ext seed
  let a := reached C E e seed
  have hAccept : seed ∈ C.itsTrial.acceptedTapes E.w E.μ E.oracle e.1 e.2 ↔
      ∃ A, C.itsTrial.decode ((E.w,e.1),a.H) = .inr A := by
    constructor
    · rintro ⟨hf,q,A,hr,hh⟩
      change trialRun C E e seed C.itsTrial.steps = .returned hf ⟨0,Fin.elim0⟩ q at hr
      rw [a.ret] at hr
      cases hr
      exact ⟨A,hh⟩
    · rintro ⟨A,hA⟩
      exact ⟨a.H,a.Q.1,A,a.ret,hA⟩
  rw [mem_preimage,Function.comp_apply,observe_reached,mem_compl_iff,hAccept]
  change (a.entry,a.outcome) ∈ rejectSet k (X p k) ↔ _
  cases hd : C.itsTrial.decode ((E.w,e.1),a.H) <;>
    simp [rejectSet,rejecting,Stop.outcome,Setup.inputs,wire,readAccept,hd]

private theorem reject_prob {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) :
    seedLaw ((observeStop C E e ∘ (trialPhase C E e).checkpoint) ⁻¹' rejectSet k (X p k))
      ≤ 1/2 := by
  rw [reject_event,measure_compl (trialSpec C E e).2.2.2.1 (measure_ne_top _ _)]
  have hHalf : (↑((1 / 2 : ℝ≥0)) : ℝ≥0∞) = (1/2 : ℝ≥0∞) := by
    simpa using (ENNReal.coe_div (p := (1 : ℝ≥0)) (r := (2 : ℝ≥0)) (by norm_num))
  have hlo : (1/2 : ℝ≥0∞) ≤ RoundAcceptance.successFloor kind := by
    rw [← hHalf]
    cases kind
    · have h : (↑((87 / 100 : ℝ≥0)) : ℝ≥0∞) = 87/100 := by
        simpa using (ENNReal.coe_div (p := (87 : ℝ≥0)) (r := (100 : ℝ≥0)) (by norm_num))
      rw [RoundAcceptance.successFloor,← h]
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by push_cast; norm_num))
    · have h : (↑((86 / 100 : ℝ≥0)) : ℝ≥0∞) = 86/100 := by
        simpa using (ENNReal.coe_div (p := (86 : ℝ≥0)) (r := (100 : ℝ≥0)) (by norm_num))
      rw [RoundAcceptance.successFloor,← h]
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by push_cast; norm_num))
  have hA := hlo.trans (trialSpec C E e).2.2.2.2
  rw [measure_univ]
  calc
    _ ≤ 1-(1/2 : ℝ≥0∞) := tsub_le_tsub_left hA _
    _ = _ := by norm_num

private theorem tail_mean {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) (t : ℕ)
    (hBound : ∀ e', (∫⁻ seed, charge C E e' seed t ∂seedLaw) ≤ totalBudget C) :
    (∫⁻ seed, (trialPhase C E e).postCost (observeStop C E e) (suffixCost C E t) seed ∂seedLaw) ≤
      totalBudget C*(1/2) + applyBudget C := by
  let ph := trialPhase C E e
  let obs := observeStop C E e
  let bad := rejectSet k (X p k)
  have hHit : MeasurableSet ph.hit := measurable_stopSet _
  have hKeep : ph.KeepsCursor := fun seed =>
    let a := reached C E e seed
    ⟨a.H,a.Q,a.d,a.cut⟩
  let thresh : Notice k (X p k) → ℝ≥0∞ :=
    fun z => bad.indicator (fun _ => totalBudget C) z + applyBudget C
  have hLocal := ph.expected_postCost_le hHit hKeep (measurable_observeStop C E e)
    (measurable_suffixCost C E t) thresh ?_
  · have hObs : Measurable (obs ∘ ph.checkpoint) :=
      (measurable_observeStop C E e).comp (ph.measurable_checkpoint hHit)
    have hBad : MeasurableSet bad := measurable_rejectSet
    let f : Seed → ℝ≥0∞ := fun seed => bad.indicator (fun _ => totalBudget C) (obs (ph.checkpoint seed))
    have hIndicator : Measurable f :=
      (measurable_const.indicator hBad).comp hObs
    have hEval : (∫⁻ seed, thresh (obs (ph.checkpoint seed)) ∂seedLaw) =
        totalBudget C * seedLaw ((obs ∘ ph.checkpoint) ⁻¹' bad) + applyBudget C := by
      calc
        _ = (∫⁻ seed, f seed ∂seedLaw) + ∫⁻ _seed, applyBudget C ∂seedLaw :=
          lintegral_add_left hIndicator _
        _ = _ := by
          have hf : (∫⁻ seed, f seed ∂seedLaw) =
              totalBudget C * seedLaw ((obs ∘ ph.checkpoint) ⁻¹' bad) :=
            lintegral_indicator_const_comp hObs hBad _
          rw [hf,lintegral_const,measure_univ,mul_one]
    change (∫⁻ seed, ph.postCost obs (suffixCost C E t) seed ∂seedLaw) ≤ _ at hLocal ⊢
    rw [hEval] at hLocal
    refine hLocal.trans ?_
    gcongr
    exact reject_prob C E e
  · intro seed
    let a := reached C E e seed
    change (∫⁻ tail, suffixCost C E t (observeStop C E e (ph.checkpoint seed),tail) ∂seedLaw) ≤
      thresh (observeStop C E e (ph.checkpoint seed))
    rw [observe_reached]
    cases hO : a.outcome with
    | inl u =>
      have hC : (∫⁻ tail, suffixCost C E t ((a.entry,.inl u),tail) ∂seedLaw) ≤ totalBudget C :=
        hBound a.entry
      refine hC.trans ?_
      have hBad : (a.entry,.inl u) ∈ bad := rfl
      change totalBudget C ≤ bad.indicator (fun _ => totalBudget C) (a.entry,.inl u) + applyBudget C
      rw [Set.indicator_of_mem hBad]
      exact le_self_add
    | inr x =>
      have hCert := (accepted_real a x hO).1
      have hGood : (a.entry,.inr x) ∉ bad := by simp [bad,rejectSet,rejecting]
      have hC : (∫⁻ tail, suffixCost C E t ((a.entry,.inr x),tail) ∂seedLaw) ≤ applyBudget C := by
        exact (lintegral_mono fun tail => le_iSup (fun u =>
          Calls.PrefixCharge (C.realization.protocol (x,a.entry.1)) E.μ E.oracle tail
            (initial a.entry) u) t).trans hCert.2.2.2.1
      refine hC.trans ?_
      change applyBudget C ≤ bad.indicator (fun _ => totalBudget C) (a.entry,.inr x) + applyBudget C
      rw [Set.indicator_of_notMem hGood,zero_add]

private theorem expected_prefix {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (hk : 0 < k) (t : ℕ) :
    ∀ e, (∫⁻ seed, charge C E e seed t ∂seedLaw) ≤ totalBudget C := by
  induction t with
  | zero =>
    intro e
    simp [charge,Calls.PrefixCharge,Protocol.runFrom]
  | succ t ih =>
    intro e
    let post := (trialPhase C E e).postCost (observeStop C E e) (suffixCost C E t)
    have hMean := tail_mean C E e t ih
    calc
      (∫⁻ seed, charge C E e seed (t+1) ∂seedLaw) ≤
          ∫⁻ seed, trialBudget C + post seed ∂seedLaw :=
        lintegral_mono (pointwise_charge C E e hk t)
      _ = trialBudget C + ∫⁻ seed, post seed ∂seedLaw := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      _ ≤ trialBudget C + (totalBudget C*(1/2) + applyBudget C) :=
        add_le_add_right hMean _
      _ = totalBudget C := by
        rw [total_is_sum C]
        have hMul : (2*(trialBudget C + applyBudget C))*(1/2) =
            trialBudget C + applyBudget C := by
          calc
            _ = ((1/2 : ℝ≥0∞)*2)*(trialBudget C + applyBudget C) := by ac_rfl
            _ = _ := by
              rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul]
        rw [hMul,two_mul]
        ac_rfl

private theorem charge_mono {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (e : Entry k) (seed : Seed) : Monotone (charge C E e seed) := by
  intro s t hst
  unfold charge Calls.PrefixCharge
  exact_mod_cast Nat.sub_le_sub_right
    (Replay.monotone_queryCount_runFrom (wholeProto C E e) E.μ E.oracle seed (initial e) hst) _

private theorem expected_total {p : RoundParameters} {kind : Kind} {k : ℕ} (C : Setup p kind k)
    (E : Execution k) (hk : 0 < k) (e : Entry k) :
    FiniteCalls.MeanCharge (wholeProto C E e) E.μ E.oracle e.1 e.2 ≤ totalBudget C := by
  change (∫⁻ seed, ⨆ t, charge C E e seed t ∂seedLaw) ≤ _
  rw [lintegral_iSup (measurable_charge C E e) (fun _ _ h seed => charge_mono C E e seed h)]
  exact iSup_le (fun t => expected_prefix C E hk t e)

private theorem rounds_progress {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (e : Entry k) :
    Calls.StartProgress (wholeProto C E e) E.μ E.oracle e.1 e.2 (totalGap C) := by
  intro seed t H Q d hr
  have h := qualitative C E t e seed
  change globalRun C E e seed t = .running H Q d at hr
  rw [Stage,hr] at h
  exact h.2

private theorem terminates {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (hk : 0 < k) (e : Entry k) :
    FiniteCalls.Terminates (wholeProto C E e) E.μ E.oracle e.1 e.2 := by
  let supCost (seed : Seed) := ⨆ t, charge C E e seed t
  have hMeas : Measurable supCost := Measurable.iSup (fun t => measurable_charge C E e t)
  have hBudget : (∫⁻ seed, supCost seed ∂seedLaw) ≤ totalBudget C := expected_total C E hk e
  have hFin : (∫⁻ seed, supCost seed ∂seedLaw) ≠ ∞ :=
    (hBudget.trans_lt (ENNReal.natCast_lt_top _)).ne
  filter_upwards [ae_lt_top hMeas hFin] with seed hSup
  by_contra hnone
  have hlarge (m : ℕ) : ∃ t, e.2.1+m ≤ (globalRun C E e seed t).queryCount := by
    induction m with
    | zero => exact ⟨0,by rfl⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      cases hrun : globalRun C E e seed t with
      | returned H A q => exact (hnone ⟨t,H,A,q,hrun⟩).elim
      | running H Q d =>
        obtain ⟨u,_,hu⟩ := rounds_progress C E e seed t H Q d hrun
        rcases hu with hCharged | ⟨H',A',q',he⟩
        · rw [hrun] at ht
          refine ⟨t+u,?_⟩
          change Q.1 < (globalRun C E e seed (t+u)).queryCount at hCharged
          change e.2.1+m ≤ Q.1 at ht
          omega
        · exact (hnone ⟨t+u,H',A',q',he⟩).elim
  obtain ⟨m,hm⟩ := exists_nat_gt ((supCost seed).toReal)
  obtain ⟨t,ht⟩ := hlarge m
  have hCast : (m : ℝ≥0∞) ≤ charge C E e seed t := by
    change (m : ℝ≥0∞) ≤ (((globalRun C E e seed t).queryCount - e.2.1 : ℕ) : ℝ≥0∞)
    exact_mod_cast (show m ≤ (globalRun C E e seed t).queryCount - e.2.1 by omega)
  have hAll : (m : ℝ≥0∞) ≤ supCost seed := hCast.trans (le_iSup _ t)
  have hM : (m : ℝ) ≤ (supCost seed).toReal := by
    simpa only [ENNReal.toReal_natCast] using (ENNReal.toReal_le_toReal (by simp) hSup.ne).2 hAll
  exact hm.not_ge hM

private theorem certified {p : RoundParameters} {kind : Kind} {k : ℕ}
    (C : Setup p kind k) (E : Execution k) (hk : 0 < k) (e : Entry k) :
    FiniteCalls.CertifiedAt (totalGap C) (wholeProto C E e) E.μ E.oracle e.1 e.2
      (totalBudget C) (outputAt C E e) := by
  refine ⟨?_,?_,terminates C E hk e,expected_total C E hk e,rounds_progress C E e⟩
  · intro seed t H Q d hr
    have hs := qualitative C E t e seed
    change globalRun C E e seed t = .running H Q d at hr
    rw [Stage,hr] at hs
    exact hs.1
  · intro seed t H A q hr
    have hs := qualitative C E t e seed
    change globalRun C E e seed t = .returned H A q at hr
    rw [Stage,hr] at hs
    exact hs

/-- Measured retry and valid provisional division, with an explicit linear bound on the
physical charges and paid progress on every tape. -/
theorem compose_rounds (p : RoundParameters) (hp : p.Valid) (kind : Kind)
    (trials : ∃ queryCoef : ℕ, ∀ k, 2*p.g ≤ k →
      ∃ T : TrialFamily k (p.cells k), T.Certified p kind queryCoef) :
    Available p kind := by
  obtain ⟨tCoef,hTrial⟩ := trials
  obtain ⟨rCoef,iCoef,hReal⟩ := RoundRealization.realization_family p hp kind
  refine ⟨2*((tCoef+1)+rCoef*32^3*p.C₀),1+iCoef*32^2*p.C₀,?_⟩
  intro k hk
  obtain ⟨T,hT⟩ := hTrial k hk
  obtain ⟨F,hF⟩ := hReal k hk
  have hG := (Parameters.trial_bounds p hp hk).g_pos
  have hK : 0 < k := by omega
  let i : Agent k := ⟨0,hK⟩
  obtain ⟨D,hReplay⟩ := Loop.compile (wire T F i)
  let C : Setup p kind k := ⟨T,F,i,tCoef,rCoef,iCoef,D,hReplay,hT,hF⟩
  refine ⟨C.family,totalGap C,?_⟩
  intro w hw μ policy hnorm hlegal h q
  let E : Execution k := ⟨w,hw,μ,hnorm,policy,hlegal⟩
  exact certified C E hK (h,q)

/-- The actual minimum is jointly readable from the weights. -/
def minimum {k : ℕ} (w : Amounts k) : ℝ := ⨅ i, w i

theorem measurable_minimum (k : ℕ) : Measurable (@minimum k) :=
  Measurable.iInf (fun i => measurable_pi_apply i)

theorem minimum_weights {k : ℕ} (w : Amounts k) (a : ℝ) (hw : WeightsValid w a) :
    WeightsValid w (minimum w) := by
  have hk : 0 < k := by
    by_contra! h
    have hk : k = 0 := by omega
    subst k
    have hs := hw.2.1
    simp at hs
  haveI : Nonempty (Agent k) := ⟨⟨0,hk⟩⟩
  have hb : BddBelow (Set.range w) := ⟨a,by rintro _ ⟨i,rfl⟩; exact (hw.2.2 i).1⟩
  have hmin : a ≤ minimum w := le_ciInf fun i => (hw.2.2 i).1
  exact ⟨hw.1.trans_le hmin,hw.2.1,fun i => ⟨ciInf_le hb i,
    (hw.2.2 i).2.trans (mul_le_mul_of_nonneg_left hmin (by norm_num))⟩⟩

end RandomizedProportionalCake.Upper.Rounds
