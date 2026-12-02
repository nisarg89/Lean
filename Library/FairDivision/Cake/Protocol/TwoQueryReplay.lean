import FairDivision.Cake.Algorithms.WeightedTwo
import FairDivision.Cake.Protocol.Calls

/-! Compile lawful two-query emulation after a frozen physical prefix. A first evaluation is
followed by a fixed second request, depending on the first response. Raw cut replies are visible
as virtual cut replies, so a proof-only virtual cut policy reconstructs the entire physical RW
transcript causally. Draws are transmitted unchanged and consume the same tape. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.Cake.TwoQueryReplay

open MeasureTheory Set
open FairDivision.Cake.WeightedTwo (DrawGapAt MeasurableFamily)

variable {X : Type*} {n : ℕ}

structure Emulation (X : Type*) (n : ℕ) [MeasurableSpace X] where
  first : X × Query n → EvalQuery n
  second : X × Query n × ℝ → Query n
  evalValue : X × EvalQuery n × ℝ × (ℝ ⊕ Point) → ℝ
  cutValue : X × CutQuery n × ℝ × (ℝ ⊕ Point) → Point
  measurable_first : Measurable first
  measurable_second : Measurable second
  measurable_evalValue : Measurable evalValue
  measurable_cutValue : Measurable cutValue

def evalReply (profile : Profile n) (q : EvalQuery n) : ℝ := (profile q.1).eval q.2.1 q.2.2

def truthful (profile : Profile n) (q : Query n) (r : ℝ ⊕ Point) : Prop :=
  match q, r with
  | .inl q, .inl r => q.2.1 ≤ q.2.2 ∧ r = evalReply profile q
  | .inr q, .inr r => q.Feasible profile ∧ q.Answers profile r
  | _, _ => False

def feasible (profile : Profile n) (q : Query n) : Prop :=
  match q with
  | .inl q => q.2.1 ≤ q.2.2
  | .inr q => q.Feasible profile

def CutSource (b : Query n) (old : Finset Point) (r : ℝ ⊕ Point) (y : Point) : Prop :=
  match b with
  | .inl _ => y ∈ old
  | .inr _ => r = .inr y

def Valid [MeasurableSpace X] (E : Emulation X n) (x : X)
    (physical virtual : Profile n) (old : Finset Point) : Prop :=
  ∀ q, feasible virtual q →
    let a := E.first (x,q)
    let v := evalReply physical a
    let b := E.second (x,q,v)
    a.2.1 ≤ a.2.2 ∧ feasible physical b ∧
      ∀ r, truthful physical b r →
        match q with
        | .inl q => (∃ e, b = .inl e) ∧ E.evalValue (x,q,v,r) = evalReply virtual q
        | .inr q =>
            let y := E.cutValue (x,q,v,r)
            q.Answers virtual y ∧ CutSource b old r y


/-- Forget the request while retaining the response type. -/
def response {n : ℕ} : QueryEvent n → ℝ ⊕ Point :=
  Sum.elim (Sum.inl ∘ Prod.snd) (Sum.inr ∘ Prod.snd)

private def request {n : ℕ} : QueryEvent n → Query n :=
  Sum.elim (Sum.inl ∘ Prod.fst) (Sum.inr ∘ Prod.fst)

def embed {n : ℕ} : QueryEvent n → Event n := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private theorem measurable_response : Measurable (@response n) :=
  (measurable_inl.comp measurable_snd).sumElim (measurable_inr.comp measurable_snd)

private theorem measurable_request : Measurable (@request n) :=
  (measurable_inl.comp measurable_fst).sumElim (measurable_inr.comp measurable_fst)

private theorem measurable_embed : Measurable (@embed n) :=
  measurable_inl.sumElim (measurable_inr.comp measurable_inl)

private theorem measurable_evalReply (profile : Profile n) : Measurable (evalReply profile) :=
  Replay.measurable_eval profile

private theorem measurable_push {n : ℕ} :
    Measurable (fun z : QueryHistory n × QueryEvent n => z.1.push z.2) :=
  Replay.measurable_historyPush

def rawEvent (profile : Profile n) (policy : CutPolicy n)
    (t : QueryHistory n) : Query n → QueryEvent n
  | .inl q => .inl (q,evalReply profile q)
  | .inr q => .inr (q,policy.reply (t,q))

private theorem measurable_rawEvent (profile : Profile n) (policy : CutPolicy n) :
    Measurable (fun z : QueryHistory n × Query n => rawEvent profile policy z.1 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_snd.prodMk ((measurable_evalReply _).comp measurable_snd))
  · exact measurable_inr.comp (measurable_snd.prodMk policy.measurable_reply)

private theorem rawEvent_truthful (profile : Profile n) (policy : CutPolicy n)
    (hpolicy : policy.Legal profile) (t : QueryHistory n) (q : Query n)
    (hq : feasible profile q) : truthful profile q (response (rawEvent profile policy t q)) := by
  cases q with
  | inl q => exact ⟨hq,rfl⟩
  | inr q => exact ⟨hq,hpolicy t q hq⟩

private def restoreEvent (profile : Profile n) (v : ℝ ⊕ Point) : Query n → QueryEvent n
  | .inl q => .inl (q,evalReply profile q)
  | .inr q => .inr (q,v.elim (fun _ => 0) id)

private theorem measurable_restoreEvent (profile : Profile n) :
    Measurable (fun z : (ℝ ⊕ Point) × Query n => restoreEvent profile z.1 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_snd.prodMk ((measurable_evalReply _).comp measurable_snd))
  · have h : Measurable (Sum.elim (fun _ : ℝ => (0 : Point)) id) :=
      measurable_const.sumElim measurable_id
    exact measurable_inr.comp (measurable_snd.prodMk (h.comp measurable_fst))

section Emulation

variable [MeasurableSpace X] (E : Emulation X n)

private def firstEvent (x : X) (profile : Profile n) (q : Query n) : EvalQuery n × ℝ :=
  let a := E.first (x,q)
  (a,evalReply profile a)

private theorem measurable_firstEvent (x : X) (profile : Profile n) :
    Measurable (firstEvent E x profile) := by
  have ha : Measurable (fun q : Query n => E.first (x,q)) :=
    E.measurable_first.comp (measurable_const.prodMk measurable_id)
  exact ha.prodMk ((measurable_evalReply profile).comp ha)

private def rawSecond (x : X) (profile : Profile n) (q : Query n) : Query n :=
  E.second (x,q,(firstEvent E x profile q).2)

private theorem measurable_rawSecond (x : X) (profile : Profile n) :
    Measurable (rawSecond E x profile) :=
  E.measurable_second.comp (measurable_const.prodMk
    (measurable_id.prodMk (measurable_firstEvent E x profile).snd))

private def restore (x : X) (profile : Profile n) (t : QueryHistory n) (e : QueryEvent n) :
    QueryHistory n :=
  let q := request e
  let a := firstEvent E x profile q
  let b := restoreEvent profile (response e) (rawSecond E x profile q)
  (t.push (.inl a)).push b

private theorem measurable_restore (x : X) (profile : Profile n) :
    Measurable (fun z : QueryHistory n × QueryEvent n => restore E x profile z.1 z.2) := by
  have hq := (measurable_request (n := n)).comp
    (measurable_snd : Measurable (Prod.snd : QueryHistory n × QueryEvent n → QueryEvent n))
  have ha : Measurable (fun z : QueryHistory n × QueryEvent n =>
      (Sum.inl (firstEvent E x profile (request z.2)) : QueryEvent n)) :=
    measurable_inl.comp ((measurable_firstEvent E x profile).comp hq)
  have hv := (measurable_response (n := n)).comp
    (measurable_snd : Measurable (Prod.snd : QueryHistory n × QueryEvent n → QueryEvent n))
  have hb := (measurable_restoreEvent profile).comp
    (hv.prodMk ((measurable_rawSecond E x profile).comp hq))
  exact measurable_push.comp ((measurable_push.comp (measurable_fst.prodMk ha)).prodMk hb)

private def restoreAt (x : X) (profile : Profile n) (start : QueryHistory n) :
    (m : ℕ) → (Fin m → QueryEvent n) → QueryHistory n
  | 0, _ => start
  | m+1, es => restore E x profile (restoreAt x profile start m (Fin.tail es)) (es 0)

/-- The entire physical query transcript, recovered causally from the virtual query transcript. -/
def restored (x : X) (profile : Profile n) (start : QueryHistory n) (vs : QueryHistory n) :
    QueryHistory n := restoreAt E x profile start vs.1 vs.2

private theorem restored_push (x : X) (profile : Profile n) (start vs : QueryHistory n)
    (e : QueryEvent n) :
    restored E x profile start (vs.push e) = restore E x profile (restored E x profile start vs) e :=
  rfl

private theorem restored_count (x : X) (profile : Profile n) (start vs : QueryHistory n) :
    (restored E x profile start vs).1 = start.1 + 2*vs.1 := by
  rcases vs with ⟨m, es⟩
  induction m with
  | zero => simp [restored,restoreAt]
  | succ m ih =>
      change (restored E x profile start ⟨m,Fin.tail es⟩).1 + 1 + 1 = _
      rw [ih (Fin.tail es)]
      dsimp
      omega

private theorem measurable_restored (x : X) (profile : Profile n) (start : QueryHistory n) :
    Measurable (restored E x profile start) := by
  apply Measurable.of_comap_le
  apply le_iInf
  intro m
  apply MeasurableSpace.comap_le_iff_le_map.2
  change Measurable (restoreAt E x profile start m)
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have ht : Measurable (Fin.tail : (Fin (m+1) → QueryEvent n) → Fin m → QueryEvent n) :=
      Measurable.of_eval fun j => measurable_pi_apply j.succ
    exact (measurable_restore E x profile).comp ((ih.comp ht).prodMk (measurable_pi_apply 0))

private def virtualAnswer (x : X) (profile : Profile n) (policy : CutPolicy n)
    (t : QueryHistory n) (q : CutQuery n) : Point :=
  let vq : Query n := .inr q
  let a := firstEvent E x profile vq
  let b := rawSecond E x profile vq
  let r := response (rawEvent profile policy (t.push (.inl a)) b)
  E.cutValue (x,q,a.2,r)

private theorem measurable_virtualAnswer (x : X) (profile : Profile n) (policy : CutPolicy n) :
    Measurable (fun z : QueryHistory n × CutQuery n => virtualAnswer E x profile policy z.1 z.2) := by
  have hq : Measurable (fun z : QueryHistory n × CutQuery n => (Sum.inr z.2 : Query n)) :=
    measurable_inr.comp measurable_snd
  have ha := (measurable_firstEvent E x profile).comp hq
  have hb := (measurable_rawSecond E x profile).comp hq
  have ht := measurable_push.comp (measurable_fst.prodMk (measurable_inl.comp ha))
  have hr := measurable_response.comp ((measurable_rawEvent profile policy).comp (ht.prodMk hb))
  exact E.measurable_cutValue.comp (measurable_const.prodMk
    (measurable_snd.prodMk (ha.snd.prodMk hr)))

def virtualPolicy (x : X) (profile : Profile n) (policy : CutPolicy n) (start : QueryHistory n) :
    CutPolicy n where
  reply z := virtualAnswer E x profile policy (restored E x profile start z.1) z.2
  measurable_reply := (measurable_virtualAnswer E x profile policy).comp
    (((measurable_restored E x profile start).comp measurable_fst).prodMk measurable_snd)

private theorem legal_virtualPolicy (x : X) (profile localProfile : Profile n)
    (old : Finset Point) (hv : Valid E x profile localProfile old)
    (policy : CutPolicy n) (hp : policy.Legal profile) (start : QueryHistory n) :
    (virtualPolicy E x profile policy start).Legal localProfile := by
  intro t q hq
  have h := hv (.inr q) hq
  let vq : Query n := .inr q
  let a := firstEvent E x profile vq
  let tr := (restored E x profile start t).push (.inl a)
  let b := rawSecond E x profile vq
  have hr := rawEvent_truthful profile policy hp tr b h.2.1
  exact (h.2.2 _ hr).1

end Emulation

section Controller

variable [MeasurableSpace X] (E : Emulation X n)

private abbrev Pending (n : ℕ) := Unit ⊕ (Query n × ℝ)
private abbrev State (X : Type*) (n : ℕ) := X × History n × Pending n

private def ready (x : X) (h : History n) : State X n := (x,h,.inl ())
private def waiting (x : X) (h : History n) (q : Query n) (v : ℝ) : State X n :=
  (x,h,.inr (q,v))

private def firstNumber {n : ℕ} : Event n → ℝ := Sum.elim Prod.snd (fun _ => 0)

private theorem measurable_firstNumber : Measurable (@firstNumber n) :=
  measurable_snd.sumElim measurable_const

private def lastReply {n : ℕ} : Event n → ℝ ⊕ Point :=
  Sum.elim (Sum.inl ∘ Prod.snd) (Sum.elim (Sum.inr ∘ Prod.snd) fun _ => .inl 0)

private theorem measurable_lastReply : Measurable (@lastReply n) :=
  (measurable_inl.comp measurable_snd).sumElim
    ((measurable_inr.comp measurable_snd).sumElim measurable_const)

private def answered (x : X) (v : ℝ) (r : ℝ ⊕ Point) : Query n → QueryEvent n
  | .inl q => .inl (q,E.evalValue (x,q,v,r))
  | .inr q => .inr (q,E.cutValue (x,q,v,r))

private theorem measurable_answered :
    Measurable (fun z : (X × ℝ × (ℝ ⊕ Point)) × Query n => answered E z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_snd.prodMk (E.measurable_evalValue.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))))
  · exact measurable_inr.comp (measurable_snd.prodMk (E.measurable_cutValue.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))))

private def observeReady (h : History n) (e : Event n) : Step n → History n × Pending n
  | .inl q => (h,.inr (q, firstNumber e))
  | .inr _ => (h.push e,.inl ())

private theorem measurable_observeReady :
    Measurable (fun z : (History n × Event n) × Step n => observeReady z.1.1 z.1.2 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_fst.fst.prodMk (measurable_inr.comp (measurable_snd.prodMk
      (measurable_firstNumber.comp measurable_fst.snd)))
  · exact (Replay.measurable_historyPush.comp measurable_fst).prodMk measurable_const

private def receive (virtual : X → Protocol n) (z : State X n × Event n) : State X n :=
  let (x,h,S) := z.1
  let e := z.2
  match S with
  | .inl _ => (x, observeReady h e ((virtual x).next h))
  | .inr (q,v) => ready x (h.push (embed (answered E x v (lastReply e) q)))

private theorem measurable_receive (virtual : X → Protocol n) (hm : MeasurableFamily virtual) :
    Measurable (receive E virtual) := by
  let F : ((X × History n) × Event n) × Pending n → State X n :=
    fun z => receive E virtual ((z.1.1.1,z.1.1.2,z.2),z.1.2)
  suffices h : Measurable F by
    exact h.comp (((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd).prodMk
      measurable_fst.snd.snd)
  apply Replay.measurable_prod_sum
  · let Y := ((X × History n) × Event n) × Unit
    have h : Measurable (fun z : Y => observeReady z.1.1.2 z.1.2 ((virtual z.1.1.1).next z.1.1.2)) :=
      (measurable_observeReady (n := n)).comp
        ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk (hm.comp measurable_fst.fst))
    exact measurable_fst.fst.fst.prodMk h
  · have he := (measurable_lastReply (n := n)).comp
      (measurable_fst.snd : Measurable (fun z : ((X × History n) × Event n) × (Query n × ℝ) => z.1.2))
    have hv := (measurable_answered E).comp ((measurable_fst.fst.fst.prodMk
      (measurable_snd.snd.prodMk he)).prodMk measurable_snd.fst)
    have hh := Replay.measurable_historyPush.comp
      (measurable_fst.fst.snd.prodMk (measurable_embed.comp hv))
    exact measurable_fst.fst.fst.prodMk (hh.prodMk measurable_const)

private def nextReady (out : X × Division n → Division n) (x : X) : Step n → Step n
  | .inl q => .inl (.inl (E.first (x,q)))
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr A) => .inr (.inr (out (x,A)))

private theorem measurable_nextReady (out : X × Division n → Division n) (ho : Measurable out) :
    Measurable (fun z : X × Step n => nextReady E out z.1 z.2) := by
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_inl.comp E.measurable_first)
  · apply Replay.measurable_prod_sum
    · exact measurable_const
    · exact measurable_inr.comp (measurable_inr.comp ho)

private def emit (virtual : X → Protocol n) (out : X × Division n → Division n)
    (s : State X n) : Step n :=
  match s.2.2 with
  | .inl _ => nextReady E out s.1 ((virtual s.1).next s.2.1)
  | .inr (q,v) => .inl (E.second (s.1,q,v))

private theorem measurable_emit (virtual : X → Protocol n) (hm : MeasurableFamily virtual)
    (out : X × Division n → Division n) (ho : Measurable out) : Measurable (emit E virtual out) := by
  let F : (X × History n) × Pending n → Step n := fun z => emit E virtual out (z.1.1,z.1.2,z.2)
  suffices h : Measurable F by
    exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  apply Replay.measurable_prod_sum
  · exact (measurable_nextReady E out ho).comp (measurable_fst.fst.prodMk (hm.comp measurable_fst))
  · exact measurable_inl.comp (E.measurable_second.comp (measurable_fst.fst.prodMk measurable_snd))

private def implementation (virtual : X → Protocol n) (hm : MeasurableFamily virtual)
    (out : X × Division n → Division n) (ho : Measurable out) (z : X × ℕ) : Protocol n :=
  Calls.compile (receive E virtual) (emit E virtual out) (measurable_receive E virtual hm)
    (measurable_emit E virtual hm out ho) z.2 (ready z.1 History.empty)

private theorem measurable_implementation (virtual : X → Protocol n) (hm : MeasurableFamily virtual)
    (out : X × Division n → Division n) (ho : Measurable out) :
    MeasurableFamily (implementation E virtual hm out ho) := by
  have h : Measurable (fun z : (X × ℕ) × History n =>
      ((z.1.2,ready z.1.1 (History.empty : History n)),z.2)) :=
    (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_const)).prodMk measurable_snd
  exact (Calls.measurable_compile (receive E virtual) (emit E virtual out)
    (measurable_receive E virtual hm) (measurable_emit E virtual hm out ho)).comp h

end Controller

section Correctness

variable [MeasurableSpace X] {E : Emulation X n}

private structure Coupling (E : Emulation X n) where
  x : X
  start : History n
  transcript : QueryHistory n
  profile : Profile n
  localProfile : Profile n
  old : Finset Point
  policy : CutPolicy n
  valid : Valid E x profile localProfile old
  lawful : policy.Legal profile

private def Coupling.localPolicy (c : Coupling E) : CutPolicy n :=
  virtualPolicy E c.x c.profile c.policy c.transcript

private theorem Coupling.lawful_local (c : Coupling E) : c.localPolicy.Legal c.localProfile :=
  legal_virtualPolicy E c.x c.profile c.localProfile c.old c.valid c.policy c.lawful c.transcript

private def Coupling.expand (c : Coupling E) := restored E c.x c.profile c.transcript

private def Coupling.firstEvent (c : Coupling E) (q : Query n) : EvalQuery n × ℝ :=
  TwoQueryReplay.firstEvent E c.x c.profile q

private def Coupling.secondQuery (c : Coupling E) (q : Query n) : Query n :=
  rawSecond E c.x c.profile q

private def Coupling.secondEvent (c : Coupling E) (tr : QueryHistory n) (q : Query n) : QueryEvent n :=
  rawEvent c.profile c.policy ((c.expand tr).push (.inl (c.firstEvent q))) (c.secondQuery q)

private theorem proper (c : Coupling E) (tr : QueryHistory n) (q : Query n)
    (hf : feasible c.localProfile q) :
    let a := c.firstEvent q
    let b := c.secondQuery q
    let raw := c.secondEvent tr q
    let e := rawEvent c.localProfile c.localPolicy tr q
    a.1.2.1 ≤ a.1.2.2 ∧ feasible c.profile b ∧
      answered E c.x a.2 (response raw) q = e ∧
      c.expand (tr.push e) = ((c.expand tr).push (.inl a)).push raw ∧
      ∀ z k, e = .inr (k,z) → z ∈ c.old ∨ ∃ l, raw = .inr (l,z) := by
  have hv := c.valid q hf
  let a := c.firstEvent q
  let b := c.secondQuery q
  let raw := c.secondEvent tr q
  let e := rawEvent c.localProfile c.localPolicy tr q
  have hr := rawEvent_truthful c.profile c.policy c.lawful
    ((c.expand tr).push (.inl a)) b hv.2.1
  have ha : answered E c.x a.2 (response raw) q = e := by
    cases q with
    | inl k =>
      change Sum.inl (k,E.evalValue (c.x,k,a.2,response raw)) = Sum.inl (k,evalReply c.localProfile k)
      have he : E.evalValue (c.x,k,a.2,response raw) = evalReply c.localProfile k := (hv.2.2 _ hr).2
      rw [he]
    | inr k => rfl
  have hreq : request e = q := by cases q <;> rfl
  have hrestore : restoreEvent c.profile (response e) b = raw := by
    have he := hv.2.2 _ hr
    cases h : b with
    | inl r =>
      change restoreEvent c.profile (response e) (.inl r) =
        rawEvent c.profile c.policy ((c.expand tr).push (.inl a)) b
      rw [h]
      rfl
    | inr r =>
      cases q with
      | inl k =>
        obtain ⟨t,ht⟩ := he.1
        have hn : (Sum.inr r : Query n) = .inl t := h.symm.trans ht
        cases hn
      | inr k =>
        have hs : CutSource b c.old (response raw) (E.cutValue (c.x,k,a.2,response raw)) := he.2
        rw [h] at hs
        have heq : response raw = response e := hs
        change restoreEvent c.profile (response e) (.inr r) =
          rawEvent c.profile c.policy ((c.expand tr).push (.inl a)) b
        rw [← heq]
        change restoreEvent c.profile
          (response (rawEvent c.profile c.policy ((c.expand tr).push (.inl a)) b)) (.inr r) = _
        rw [h]
        rfl
  refine ⟨hv.1,hv.2.1,ha,?_ , ?_⟩
  · change c.expand (tr.push e) = ((c.expand tr).push (.inl a)).push raw
    unfold Coupling.expand
    rw [restored_push,restore,hreq]
    exact congrArg (QueryHistory.push _) hrestore
  · intro z k he
    cases q with
    | inl t =>
      have hd : (Sum.inl (t,evalReply c.localProfile t) : QueryEvent n) = .inr (k,z) := he
      cases hd
    | inr q =>
      have hz : E.cutValue (c.x,q,a.2,response raw) = z := congrArg
        (fun e : QueryEvent n => (response e).elim (fun _ => (0 : Point)) id) he
      have hh : CutSource b c.old (response raw) (E.cutValue (c.x,q,a.2,response raw)) :=
        (hv.2.2 _ hr).2
      rw [hz] at hh
      cases hb : b with
      | inl r =>
        rw [hb] at hh
        exact Or.inl hh
      | inr r =>
        have hresp : response raw = .inr z := by
          rw [hb] at hh
          exact hh
        refine Or.inr ⟨r,?_⟩
        change rawEvent c.profile c.policy ((c.expand tr).push (.inl a)) b = _
        rw [hb]
        change (.inr (r,c.policy.reply (((c.expand tr).push (.inl a)),r)) : QueryEvent n) = .inr (r,z)
        have hvv : response (rawEvent c.profile c.policy ((c.expand tr).push (.inl a)) b) = .inr z := hresp
        rw [hb] at hvv
        exact congrArg (fun y : Point => (Sum.inr (r,y) : QueryEvent n)) (Sum.inr.inj hvv)

private theorem cut_push {h : History n} {e : Event n} {x : Point} :
    (h.push e).HasCut x ↔ h.HasCut x ∨ ∃ q, e = .inr (.inl (q,x)) := by
  rcases h with ⟨m,es⟩
  constructor
  · rintro ⟨i,q,hi⟩
    change Fin (m+1) at i
    induction i using Fin.cases with
    | zero => exact Or.inr ⟨q,hi⟩
    | succ j => exact Or.inl ⟨j,q,hi⟩
  · rintro (⟨i,q,hq⟩ | ⟨q,hq⟩)
    · exact ⟨i.succ,q,hq⟩
    · exact ⟨(0 : Fin (m+1)),q,hq⟩

private def CopiesCuts (old : Finset Point) (virtual physical : History n) : Prop :=
  ∀ z, virtual.HasCut z → z ∉ old → physical.HasCut z

private theorem copy_push (c : Coupling E) {v h : History n} (hh : CopiesCuts c.old v h)
    (a : EvalQuery n × ℝ) (e raw : QueryEvent n)
    (he : ∀ z k, e = .inr (k,z) → z ∈ c.old ∨ ∃ l, raw = .inr (l,z)) :
    CopiesCuts c.old (v.push (embed e)) ((h.push (.inl a)).push (embed raw)) := by
  intro z hz ho
  rcases cut_push.1 hz with hv | ⟨q,hq⟩
  · exact cut_push.2 (Or.inl (cut_push.2 (Or.inl (hh z hv ho))))
  · have he' : e = .inr (q,z) := by cases e <;> simp_all [embed]
    rcases he z q he' with hop | ⟨l,hl⟩
    · exact (ho hop).elim
    · exact cut_push.2 (Or.inr ⟨l,congrArg embed hl⟩)

private theorem copy_draw {old : Finset Point} {v h : History n} (hh : CopiesCuts old v h) (x : Point) :
    CopiesCuts old (v.push (.inr (.inr x))) (h.push (.inr (.inr x))) := by
  intro z hp hn
  rcases cut_push.1 hp with hp | ⟨q,hq⟩
  · exact cut_push.2 (Or.inl (hh z hp hn))
  · cases hq

private theorem advance_query (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (h : History n) (tr : QueryHistory n) (d : ℕ) (q : Query n)
    (hq : p.next h = .inl q) :
    p.advance profile policy seed (.running h tr d) =
      .running (h.push (embed (rawEvent profile policy tr q))) (tr.push (rawEvent profile policy tr q)) d := by
  cases q <;> simp [Protocol.advance,hq,embed,rawEvent,evalReply]

end Correctness

section Aligned

variable [MeasurableSpace X] {E : Emulation X n}

private structure Runtime (E : Emulation X n) where
  coupling : Coupling E
  virtual : X → Protocol n
  virtual_measurable : MeasurableFamily virtual
  output : X × Division n → Division n
  output_measurable : Measurable output

private def Runtime.actualProtocol (r : Runtime E) : Protocol n :=
  implementation E r.virtual r.virtual_measurable r.output r.output_measurable
    (r.coupling.x,r.coupling.start.1)

private def Runtime.virtualProtocol (r : Runtime E) : Protocol n := r.virtual r.coupling.x

private def Runtime.raw (r : Runtime E) (seed : Seed) : ℕ → RunState n :=
  r.actualProtocol.runFrom r.coupling.profile r.coupling.policy seed
    (.running r.coupling.start r.coupling.transcript 0)

private def Runtime.localRun (r : Runtime E) (seed : Seed) : ℕ → RunState n :=
  r.virtualProtocol.run r.coupling.localProfile r.coupling.localPolicy seed

private def Runtime.observed (r : Runtime E) (h : History n) : State X n :=
  Calls.scan (receive E r.virtual) r.coupling.start.1 (ready r.coupling.x History.empty) h

private theorem Runtime.next (r : Runtime E) (h : History n) :
    r.actualProtocol.next h = emit E r.virtual r.output (r.observed h) := rfl

private theorem Runtime.observe_push (r : Runtime E) (h : History n) (e : Event n)
    (hh : r.coupling.start.1 ≤ h.1) :
    r.observed (h.push e) = receive E r.virtual (r.observed h,e) :=
  Calls.scan_push _ _ _ _ _ hh

private theorem Runtime.raw_succ (r : Runtime E) (seed : Seed) (t : ℕ) :
    r.raw seed (t+1) = r.actualProtocol.advance r.coupling.profile r.coupling.policy seed (r.raw seed t) :=
  rfl

private theorem Runtime.local_succ (r : Runtime E) (seed : Seed) (t : ℕ) :
    r.localRun seed (t+1) = r.virtualProtocol.advance r.coupling.localProfile
      r.coupling.localPolicy seed (r.localRun seed t) := rfl

private structure Frame (c : Coupling E) where
  virtualHistory : History n
  virtualQueries : QueryHistory n
  draws : ℕ
  history : History n
  length_ge : c.start.1 ≤ history.1
  cuts : CopiesCuts c.old virtualHistory history

private def Frame.localState {c : Coupling E} (f : Frame c) : RunState n :=
  .running f.virtualHistory f.virtualQueries f.draws

private def Frame.physicalState {c : Coupling E} (f : Frame c) : RunState n :=
  .running f.history (c.expand f.virtualQueries) f.draws

private def Frame.partialHistory {c : Coupling E} (f : Frame c) (q : Query n) : History n :=
  f.history.push (.inl (c.firstEvent q))

private def Frame.partialState {c : Coupling E} (f : Frame c) (q : Query n) : RunState n :=
  .running (f.partialHistory q) ((c.expand f.virtualQueries).push (.inl (c.firstEvent q))) f.draws

private def Frame.onDraw {c : Coupling E} (f : Frame c) (x : Point) : Frame c :=
  ⟨f.virtualHistory.push (.inr (.inr x)), f.virtualQueries, f.draws+1, f.history.push (.inr (.inr x)),
    f.length_ge.trans (Nat.le_succ _), copy_draw f.cuts x⟩

private def Frame.onQuery {c : Coupling E} (f : Frame c) (q : Query n)
    (hl : feasible c.localProfile q) : Frame c :=
  let a := c.firstEvent q
  let raw := c.secondEvent f.virtualQueries q
  let e := rawEvent c.localProfile c.localPolicy f.virtualQueries q
  ⟨f.virtualHistory.push (embed e),f.virtualQueries.push e,f.draws,
    (f.partialHistory q).push (embed raw),f.length_ge.trans (by
      simp only [Frame.partialHistory, History.push]
      omega),
    copy_push c f.cuts a e raw (proper c f.virtualQueries q hl).2.2.2.2⟩

private def ReadyAt (r : Runtime E) (seed : Seed) (t u : ℕ) (f : Frame r.coupling) : Prop :=
  r.raw seed t = f.physicalState ∧ r.localRun seed u = f.localState ∧
    r.observed f.history = ready r.coupling.x f.virtualHistory

private def WaitingAt (r : Runtime E) (seed : Seed) (t u : ℕ) (f : Frame r.coupling)
    (q : Query n) : Prop :=
  r.raw seed t = f.partialState q ∧ r.localRun seed u = f.localState ∧
    r.observed (f.partialHistory q) = waiting r.coupling.x f.virtualHistory q (r.coupling.firstEvent q).2 ∧
    r.virtualProtocol.next f.virtualHistory = .inl q

private def ReturnedAt (r : Runtime E) (seed : Seed) (t u : ℕ) : Prop :=
  ∃ h vh V q, r.raw seed t = .returned h (r.output (r.coupling.x,V)) (r.coupling.transcript.1+2*q) ∧
    r.localRun seed u = .returned vh V q ∧ CopiesCuts r.coupling.old vh h

private theorem ReadyAt.initial (r : Runtime E) (seed : Seed) : ∃ f, ReadyAt r seed 0 0 f := by
  let f : Frame r.coupling := ⟨History.empty,QueryHistory.empty,0,r.coupling.start,le_rfl,
    fun _ ⟨i,_,_⟩ => Fin.elim0 i⟩
  refine ⟨f,rfl,rfl,?_⟩
  exact Calls.scan_of_le _ _ _ _ le_rfl

private theorem ReadyAt.query {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    (h : ReadyAt r seed t u f) (q : Query n) (hq : r.virtualProtocol.next f.virtualHistory = .inl q) :
    WaitingAt r seed (t+1) u f q := by
  have hr : r.actualProtocol.next f.history = .inl (.inl (E.first (r.coupling.x,q))) := by
    rw [r.next,h.2.2]
    change nextReady E r.output r.coupling.x (r.virtualProtocol.next f.virtualHistory) = _
    rw [hq]
    rfl
  refine ⟨?_,h.2.1,?_,hq⟩
  · rw [r.raw_succ,h.1]
    exact advance_query _ _ _ _ _ _ _ _ hr
  · rw [Frame.partialHistory,r.observe_push _ _ f.length_ge,h.2.2]
    change (r.coupling.x,observeReady f.virtualHistory (.inl (r.coupling.firstEvent q))
      (r.virtualProtocol.next f.virtualHistory)) = _
    rw [hq]
    rfl

private theorem ReadyAt.draw {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    (h : ReadyAt r seed t u f) (hq : r.virtualProtocol.next f.virtualHistory = .inr (.inl ())) :
    ReadyAt r seed (t+1) (u+1) (f.onDraw (seed f.draws)) := by
  have hr : r.actualProtocol.next f.history = .inr (.inl ()) := by
    rw [r.next,h.2.2]
    change nextReady E r.output r.coupling.x (r.virtualProtocol.next f.virtualHistory) = _
    rw [hq]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [r.raw_succ,h.1]
    simp only [Frame.physicalState,Protocol.advance,hr]
    rfl
  · rw [r.local_succ,h.2.1]
    simp only [Frame.localState,Protocol.advance,hq]
    rfl
  · change r.observed (f.history.push (.inr (.inr (seed f.draws)))) = _
    rw [r.observe_push _ _ f.length_ge,h.2.2]
    change (r.coupling.x,observeReady f.virtualHistory (.inr (.inr (seed f.draws)))
      (r.virtualProtocol.next f.virtualHistory)) = _
    rw [hq]
    rfl

private theorem ReadyAt.returns {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    (h : ReadyAt r seed t u f) (V : Division n)
    (hv : r.virtualProtocol.next f.virtualHistory = .inr (.inr V)) :
    ReturnedAt r seed (t+1) (u+1) := by
  have hr : r.actualProtocol.next f.history = .inr (.inr (r.output (r.coupling.x,V))) := by
    rw [r.next,h.2.2]
    change nextReady E r.output r.coupling.x (r.virtualProtocol.next f.virtualHistory) = _
    rw [hv]
    rfl
  refine ⟨f.history,f.virtualHistory,V,f.virtualQueries.1,?_,?_,f.cuts⟩
  · rw [r.raw_succ,h.1]
    simp only [Frame.physicalState,Protocol.advance,hr]
    rw [Coupling.expand,restored_count]
  · rw [r.local_succ,h.2.1]
    simp only [Frame.localState,Protocol.advance,hv]

private theorem WaitingAt.finish {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    {q : Query n} (h : WaitingAt r seed t u f q) (hq : feasible r.coupling.localProfile q) :
    ReadyAt r seed (t+1) (u+1) (f.onQuery q hq) := by
  have hr : r.actualProtocol.next (f.partialHistory q) = .inl (r.coupling.secondQuery q) := by
    rw [r.next,h.2.2.1]
    rfl
  have hp := proper r.coupling f.virtualQueries q hq
  refine ⟨?_,?_,?_⟩
  · rw [r.raw_succ,h.1]
    unfold Frame.partialState
    rw [advance_query _ _ _ _ _ _ _ _ hr]
    change RunState.running _ (((r.coupling.expand f.virtualQueries).push
      (.inl (r.coupling.firstEvent q))).push (r.coupling.secondEvent f.virtualQueries q)) _ =
      RunState.running _ (r.coupling.expand (f.virtualQueries.push
        (rawEvent r.coupling.localProfile r.coupling.localPolicy f.virtualQueries q))) _
    rw [hp.2.2.2.1]
    rfl
  · rw [r.local_succ,h.2.1]
    exact advance_query _ _ _ _ _ _ _ _ h.2.2.2
  · change r.observed ((f.partialHistory q).push (embed (r.coupling.secondEvent f.virtualQueries q))) = _
    rw [r.observe_push _ _ (f.length_ge.trans (Nat.le_succ _)),h.2.2.1]
    have he : lastReply (embed (r.coupling.secondEvent f.virtualQueries q)) =
        response (r.coupling.secondEvent f.virtualQueries q) := by
      cases r.coupling.secondEvent f.virtualQueries q <;> rfl
    change ready r.coupling.x (f.virtualHistory.push (embed (answered E r.coupling.x
      (r.coupling.firstEvent q).2 (lastReply (embed (r.coupling.secondEvent f.virtualQueries q))) q))) = _
    rw [he,hp.2.2.1]
    rfl

end Aligned

section Replay

variable [MeasurableSpace X] {E : Emulation X n}

private abbrev LocallyLegal (r : Runtime E) :=
  r.virtualProtocol.Legal r.coupling.localProfile r.coupling.localPolicy

private theorem Frame.query_feasible {r : Runtime E} (hl : LocallyLegal r) {seed : Seed} {u : ℕ}
    {f : Frame r.coupling} {q : Query n} (hh : r.localRun seed u = f.localState)
    (hq : r.virtualProtocol.next f.virtualHistory = .inl q) : feasible r.coupling.localProfile q := by
  have hv := hl seed u f.virtualHistory f.virtualQueries f.draws hh
  cases q <;> simpa only [hq,feasible] using hv

private theorem ReturnedAt.physical_succ {r : Runtime E} {seed : Seed} {t u : ℕ}
    (h : ReturnedAt r seed t u) : ReturnedAt r seed (t+1) u := by
  obtain ⟨h,vh,V,q,hr,hv,hc⟩ := h
  exact ⟨h,vh,V,q,by rw [r.raw_succ,hr]; rfl,hv,hc⟩

private theorem ReturnedAt.virtual_succ {r : Runtime E} {seed : Seed} {t u : ℕ}
    (h : ReturnedAt r seed t u) : ReturnedAt r seed t (u+1) := by
  obtain ⟨h,vh,V,q,hr,hv,hc⟩ := h
  exact ⟨h,vh,V,q,hr,by rw [r.local_succ,hv]; rfl,hc⟩

private theorem from_physical (r : Runtime E) (hl : LocallyLegal r) (seed : Seed) (t : ℕ) :
    ∃ u, (∃ f, ReadyAt r seed t u f) ∨ (∃ f q, WaitingAt r seed t u f q) ∨ ReturnedAt r seed t u := by
  induction t with
  | zero => exact ⟨0,Or.inl (ReadyAt.initial r seed)⟩
  | succ t ih =>
    obtain ⟨u,⟨f,hr⟩ | ⟨f,q,hw⟩ | he⟩ := ih
    · cases h : r.virtualProtocol.next f.virtualHistory with
      | inl q => exact ⟨u,Or.inr (Or.inl ⟨f,q,hr.query q h⟩)⟩
      | inr st =>
        cases st with
        | inl d => cases d; exact ⟨u+1,Or.inl ⟨_,hr.draw h⟩⟩
        | inr V => exact ⟨u+1,Or.inr (Or.inr (hr.returns V h))⟩
    · exact ⟨u+1,Or.inl ⟨_,hw.finish (Frame.query_feasible hl hw.2.1 hw.2.2.2)⟩⟩
    · exact ⟨u,Or.inr (Or.inr he.physical_succ)⟩

private theorem from_virtual (r : Runtime E) (hl : LocallyLegal r) (seed : Seed) (u : ℕ) :
    ∃ t, (∃ f, ReadyAt r seed t u f) ∨ ReturnedAt r seed t u := by
  induction u with
  | zero => exact ⟨0,Or.inl (ReadyAt.initial r seed)⟩
  | succ u ih =>
    obtain ⟨t,⟨f,hr⟩ | he⟩ := ih
    · cases h : r.virtualProtocol.next f.virtualHistory with
      | inl q =>
        have hq := Frame.query_feasible hl hr.2.1 h
        exact ⟨t+1+1,Or.inl ⟨_,(hr.query q h).finish hq⟩⟩
      | inr st =>
        cases st with
        | inl d => cases d; exact ⟨t+1,Or.inl ⟨_,hr.draw h⟩⟩
        | inr V => exact ⟨t+1,Or.inr (hr.returns V h)⟩
    · exact ⟨t,Or.inr he.virtual_succ⟩

private theorem physical_legal (r : Runtime E) (hl : LocallyLegal r) (seed : Seed) (t : ℕ)
    (h : History n) (q : QueryHistory n) (d : ℕ) (hh : r.raw seed t = .running h q d) :
    match r.actualProtocol.next h with | .inl req => feasible r.coupling.profile req | .inr _ => True := by
  obtain ⟨u,⟨f,hr⟩ | ⟨f,vq,hw⟩ | ⟨hf,vh,V,qv,he,_,_⟩⟩ := from_physical r hl seed t
  · have he : h = f.history := (RunState.running.inj (hh.symm.trans hr.1)).1
    rw [he,r.next,hr.2.2]
    change (match nextReady E r.output r.coupling.x (r.virtualProtocol.next f.virtualHistory) with
      | .inl req => feasible r.coupling.profile req | .inr _ => True)
    cases hq : r.virtualProtocol.next f.virtualHistory with
    | inl vq =>
      rw [nextReady]
      exact (proper r.coupling f.virtualQueries vq (Frame.query_feasible hl hr.2.1 hq)).1
    | inr s => cases s <;> exact trivial
  · have he : h = f.partialHistory vq := (RunState.running.inj (hh.symm.trans hw.1)).1
    rw [he,r.next,hw.2.2.1]
    exact (proper r.coupling f.virtualQueries vq (Frame.query_feasible hl hw.2.1 hw.2.2.2)).2.1
  · cases hh.symm.trans he

private def Progress (q : ℕ) (s : RunState n) : Prop :=
  q < s.queryCount ∨ ∃ h A c, s = .returned h A c

private theorem WaitingAt.progress {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    {q : Query n} (h : WaitingAt r seed t u f q) (hq : feasible r.coupling.localProfile q) :
    Progress ((r.raw seed t).queryCount) (r.raw seed (t+1)) := by
  rw [h.1,(h.finish hq).1]
  apply Or.inl
  simp only [Frame.partialState, Frame.physicalState, Frame.onQuery, RunState.queryCount,
    QueryHistory.push, Coupling.expand, restored_count]
  omega

private theorem ReadyAt.progress {r : Runtime E} {seed : Seed} {t u : ℕ} {f : Frame r.coupling}
    (h : ReadyAt r seed t u f) (k : ℕ)
    (hp : Progress f.virtualQueries.1 (r.localRun seed (u+k))) :
    ∃ a ≤ k, Progress ((r.raw seed t).queryCount) (r.raw seed (t+a)) := by
  induction k generalizing t u f with
  | zero => simp [Progress,h.2.1,Frame.localState,RunState.queryCount] at hp
  | succ k ih =>
    cases hq : r.virtualProtocol.next f.virtualHistory with
    | inl q =>
      refine ⟨1,by omega,Or.inl ?_⟩
      rw [h.1,(h.query q hq).1]
      simp [Frame.physicalState,Frame.partialState, RunState.queryCount, QueryHistory.push]
    | inr st =>
      cases st with
      | inl e =>
        cases e
        have hd := h.draw hq
        have hp' : Progress ((f.onDraw (seed f.draws)).virtualQueries.1)
            (r.localRun seed ((u+1)+k)) := by
          simpa only [Frame.onDraw,show (u+1)+k = u+(k+1) by omega] using hp
        obtain ⟨a,ha,he⟩ := ih hd hp'
        refine ⟨a+1,by omega,?_⟩
        rw [hd.1] at he
        rw [h.1,show t+(a+1) = (t+1)+a by omega]
        exact he
      | inr V =>
        obtain ⟨h,vh,A,q,hp,_,_⟩ := h.returns V hq
        exact ⟨1,by omega,Or.inr ⟨_,_,_,hp⟩⟩

private theorem physical_progress (r : Runtime E) (hl : LocallyLegal r)
    (gap : DrawGapAt r.virtualProtocol r.coupling.localProfile 4)
    (seed : Seed) (t : ℕ) (h : History n) (q : QueryHistory n) (d : ℕ)
    (hh : r.raw seed t = .running h q d) :
    ∃ a ≤ 5, q.1 < (r.raw seed (t+a)).queryCount ∨
      ∃ hf A qf, r.raw seed (t+a) = .returned hf A qf := by
  suffices hs : ∃ a ≤ 5, Progress ((r.raw seed t).queryCount) (r.raw seed (t+a)) by
    simpa only [hh,RunState.queryCount,Progress] using hs
  obtain ⟨u,⟨f,hr⟩ | ⟨f,vq,hw⟩ | ⟨hf,vh,V,qv,he,_,_⟩⟩ := from_physical r hl seed t
  · obtain ⟨k,hk,hp⟩ := gap r.coupling.localPolicy r.coupling.lawful_local
      seed u f.virtualHistory f.virtualQueries f.draws hr.2.1
    obtain ⟨a,ha,has⟩ := hr.progress k hp
    exact ⟨a,ha.trans hk,has⟩
  · exact ⟨1,by decide,hw.progress (Frame.query_feasible hl hw.2.1 hw.2.2.2)⟩
  · cases hh.symm.trans he

end Replay

/-- A single measurable, globally legal proof-only oracle couples all tapes. Its cut reply uses
only the preceding virtual RW transcript and the current request. The relation on returns
transfers the full physical charge and provenance. -/
theorem compile [MeasurableSpace X] (E : Emulation X n)
    (virtual : X → Protocol n) (hm : MeasurableFamily virtual)
    (output : X × Division n → Division n) (ho : Measurable output) :
    ∃ implementation : X × ℕ → Protocol n, MeasurableFamily implementation ∧
      ∀ (x : X) (start : History n) (tr : QueryHistory n) (profile localProfile : Profile n)
        (old : Finset Point) (hp : Valid E x profile localProfile old)
        (policy : CutPolicy n) (hpolicy : policy.Legal profile),
        ∃ localPolicy : CutPolicy n, localPolicy.Legal localProfile ∧
          let p := virtual x
          let step := implementation (x,start.1)
          let physical := fun seed => step.runFrom profile policy seed (.running start tr 0)
          let localRun := p.run localProfile localPolicy
          p.Legal localProfile localPolicy →
          (∀ seed t h q d, physical seed t = .running h q d →
            match step.next h with | .inl ask => feasible profile ask | .inr _ => True) ∧
          (∀ seed t h A q, physical seed t = .returned h A q →
            ∃ u vh V vq, localRun seed u = .returned vh V vq ∧ A = output (x,V) ∧
              q = tr.1 + 2*vq ∧ (∀ z, vh.HasCut z → z ∉ old → h.HasCut z)) ∧
          (∀ seed u vh V vq, localRun seed u = .returned vh V vq →
            ∃ t h, physical seed t = .returned h (output (x,V)) (tr.1 + 2*vq)) ∧
          (DrawGapAt p localProfile 4 → ∀ seed t h q d, physical seed t = .running h q d →
            ∃ u ≤ 5, q.1 < (physical seed (t + u)).queryCount ∨
              ∃ hf A qf, physical seed (t + u) = .returned hf A qf) := by
  refine ⟨implementation E virtual hm output ho,measurable_implementation E virtual hm output ho,?_⟩
  intro x start tr profile localProfile old hvalid policy hpolicy
  let c : Coupling E := ⟨x,start,tr,profile,localProfile,old,policy,hvalid,hpolicy⟩
  let r : Runtime E := ⟨c,virtual,hm,output,ho⟩
  refine ⟨c.localPolicy,c.lawful_local,?_⟩
  dsimp only
  intro hl
  refine ⟨physical_legal r hl, ?_, ?_, fun hg => physical_progress r hl hg⟩
  · intro seed t h A q hp
    change r.raw seed t = .returned h A q at hp
    obtain ⟨u,⟨f,hf⟩ | ⟨f,vq,hf⟩ | ⟨hf,vh,V,vq,he,hv,hc⟩⟩ := from_physical r hl seed t
    · cases hp.symm.trans hf.1
    · cases hp.symm.trans hf.1
    · obtain ⟨rfl,rfl,rfl⟩ := RunState.returned.inj (hp.symm.trans he)
      exact ⟨u,vh,V,vq,hv,rfl,rfl,hc⟩
  · intro seed u vh V q hv
    change r.localRun seed u = .returned vh V q at hv
    obtain ⟨t,⟨f,hf⟩ | ⟨h,uh,U,uq,hp,hu,hc⟩⟩ := from_virtual r hl seed u
    · cases hv.symm.trans hf.2.1
    · obtain ⟨rfl,rfl,rfl⟩ := RunState.returned.inj (hv.symm.trans hu)
      exact ⟨t,h,hp⟩


end FairDivision.Cake.TwoQueryReplay
