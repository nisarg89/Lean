import FairDivision.Cake.Algorithms.EvenPaz
import FairDivision.Cake.Protocol.Replay

/-! # The history-only Even–Paz controller -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Fallback.EvenPazController

open MeasureTheory Set
open EvenPaz (Allocation budget issue execute toDivision)

/-- Presence, reply type (cut if true), and the two reply payloads. -/
abbrev Reply := Bool × Bool × ℝ × Point
abbrev Input := ℕ → Reply
abbrev Entry (n : ℕ) := Query n × Reply
abbrev Signal (n : ℕ) (α : Type) := (Query n ⊕ Unit) ⊕ (ℕ × α)
abbrev Parser (n : ℕ) (α : Type) := Input → ℕ → Signal n α

private def absent : Reply := (false, false, 0, 0)
private def evalReply (v : ℝ) : Reply := (true, false, v, 0)
private def cutReply (v : Point) : Reply := (true, true, 0, v)

private def decode {n : ℕ} : Event n → Reply
  | .inl (_, y) => evalReply y
  | .inr (.inl (_, y)) => cutReply y
  | .inr (.inr _) => absent

private def want {n : ℕ} {α : Type} (q : Query n) : Signal n α := .inl (.inl q)
private def fail {n : ℕ} {α : Type} : Signal n α := .inl (.inr ())
private def done {n : ℕ} {α : Type} (c : ℕ) (a : α) : Signal n α := .inr (c, a)

private def bind {n : ℕ} {α β : Type} (p : Parser n α) (k : α → Parser n β) : Parser n β :=
  fun u c ↦ (p u c).elim Sum.inl (fun (j, a) ↦ k a u j)

private def feed {n : ℕ} (I : Interval) (s : Stage.State n) (q : Query n) (r : Reply) :
    Unit ⊕ Stage.State n :=
  q.elim (fun e ↦ if r.2.1 then .inl () else .inr (Stage.receiveEval I e.1 (s.ready, r.2.2.1)))
    (fun e ↦ if r.2.1 then .inr (Stage.receiveCut e.1 (s.ready, r.2.2.2)) else .inl ())

/-- Fold supplied observations over the audited public stage. A missing observation exposes the
next request; it is never filled with a default answer. -/
def stage {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    ℕ → Stage.State n → Parser n (Stage.Output n)
  | fuel, s, u, c => (Stage.command kind roster I s).elim (fun q ↦
      let r := u c
      if r.1 = false then want q
      else match fuel with
      | 0 => fail
      | t + 1 => (feed I s q r).elim (fun _ ↦ fail) (fun s' ↦ stage kind roster I t s' u (c + 1)))
      (fun r ↦ r.elim (fun _ ↦ fail) (done c))

private def entryState {n : ℕ} (roster : Finset (Agent n)) (I : Interval) : Stage.State n :=
  .inl (roster, fun _ ↦ I.1)

private def merge {n : ℕ} (l : Finset (Agent n)) (a b : Allocation n) : Allocation n :=
  fun i ↦ if i ∈ l then a i else b i

/-- Depth-first parsing. Splitting and assigning a singleton consume no observations. -/
def parse {n : ℕ} (kind : Kind) : ℕ → Finset (Agent n) → Interval → Parser n (Allocation n)
  | d, roster, I, u, c =>
    if roster.card = 1 then done c (fun _ ↦ I)
    else match d with
    | 0 => fail
    | d + 1 => (bind (stage kind roster I (2 * n) (entryState roster I)) fun o ↦
      bind (parse kind d o.1 o.2.2.2.1) fun a ↦ bind (parse kind d o.2.1 o.2.2.2.2) fun b _ j ↦
        done j (merge o.1 a b)) u c

private theorem measurable_match {X A B Y : Type} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] {l : X × A → Y} {r : X × B → Y}
    (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun z : X × (A ⊕ B) ↦ z.2.elim (fun a ↦ l (z.1, a)) (fun b ↦ r (z.1, b))) := by
  have he := (hl.sumElim hr).comp (MeasurableEquiv.prodSumDistrib X A B).measurable
  convert he using 1
  funext z
  rcases z with ⟨x, a | b⟩ <;> rfl

private theorem measurable_bind {n : ℕ} {X α β : Type} [MeasurableSpace X]
    [MeasurableSpace α] [MeasurableSpace β] {p : X → Signal n α} {k : X × (ℕ × α) → Signal n β}
    (hp : Measurable p) (hk : Measurable k) :
    Measurable (fun x ↦ (p x).elim Sum.inl (fun a ↦ k (x, a))) :=
  (measurable_match (measurable_inl.comp measurable_snd) hk).comp (measurable_id.prodMk hp)

private theorem measurable_ready {n : ℕ} : Measurable (@Stage.State.ready n) :=
  measurable_id.sumElim measurable_fst

private theorem measurable_read : Measurable (fun p : Input × ℕ ↦ p.1 p.2) :=
  measurable_from_prod_countable_left fun c ↦ measurable_pi_apply c

private theorem measurable_feed {n : ℕ} :
    Measurable (fun p : (Interval × Stage.State n × Reply) × Query n ↦
      feed p.1.1 p.1.2.1 p.2 p.1.2.2) := by
  let X := Interval × Stage.State n × Reply
  let l (p : X × EvalQuery n) : Unit ⊕ Stage.State n :=
    if p.1.2.2.2.1 then .inl ()
    else .inr (Stage.receiveEval p.1.1 p.2.1 (p.1.2.1.ready, p.1.2.2.2.2.1))
  let r (p : X × CutQuery n) : Unit ⊕ Stage.State n :=
    if p.1.2.2.2.1 then .inr (Stage.receiveCut p.2.1 (p.1.2.1.ready, p.1.2.2.2.2.2)) else .inl ()
  have hl : Measurable l := by
    have hv : Measurable (fun p : X × EvalQuery n ↦
        Stage.receiveEval p.1.1 p.2.1 (p.1.2.1.ready, p.1.2.2.2.2.1)) :=
      Stage.measurable_receiveEval_joint.comp (measurable_snd.fst.prodMk
        (measurable_fst.fst.prodMk ((measurable_ready.comp measurable_fst.snd.fst).prodMk
          measurable_fst.snd.snd.snd.snd.fst)))
    exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd.snd.snd.fst measurable_const)
      measurable_const (measurable_inr.comp hv)
  have hr : Measurable r := by
    have hv : Measurable (fun p : X × CutQuery n ↦
        Stage.receiveCut p.2.1 (p.1.2.1.ready, p.1.2.2.2.2.2)) :=
      Stage.measurable_receiveCut_joint.comp (measurable_snd.fst.prodMk
        ((measurable_ready.comp measurable_fst.snd.fst).prodMk measurable_fst.snd.snd.snd.snd.snd))
    exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd.snd.snd.fst measurable_const)
      (measurable_inr.comp hv) measurable_const
  exact measurable_match hl hr

private abbrev StageInput (n : ℕ) := Finset (Agent n) × Interval × Stage.State n × Input × ℕ

set_option maxHeartbeats 2000000 in
theorem measurable_stage {n : ℕ} (kind : Kind) (fuel : ℕ) :
    Measurable (fun p : StageInput n ↦ stage kind p.1 p.2.1 fuel p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let X := StageInput n
  let Y := X × Query n
  let read (p : Y) : Reply := p.1.2.2.2.1 p.1.2.2.2.2
  have hr : Measurable read := measurable_read.comp measurable_fst.snd.snd.snd
  have hcmd : Measurable (fun p : X ↦ Stage.command kind p.1 p.2.1 p.2.2.1) :=
    (Stage.measurable_command_joint kind).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  let finish : X × Stage.Result n → Signal n (Stage.Output n) :=
    fun p ↦ p.2.elim (fun _ ↦ fail) (done p.1.2.2.2.2)
  have hf : Measurable finish := measurable_match measurable_const
    (measurable_inr.comp (measurable_fst.snd.snd.snd.snd.prodMk measurable_snd))
  have hw : Measurable (fun p : Y ↦ (want p.2 : Signal n (Stage.Output n))) :=
    measurable_inl.comp (measurable_inl.comp measurable_snd)
  induction fuel with
  | zero =>
    let req (p : Y) : Signal n (Stage.Output n) := if (read p).1 = false then want p.2 else fail
    have hreq : Measurable req := Measurable.ite (measurableSet_eq_fun hr.fst measurable_const)
      hw measurable_const
    exact (measurable_match hreq hf).comp (measurable_id.prodMk hcmd)
  | succ t ih =>
    let f (p : Y) := feed p.1.2.1 p.1.2.2.1 p.2 (read p)
    have hfeed : Measurable f := measurable_feed.comp ((measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.fst.prodMk hr)).prodMk measurable_snd)
    let k (p : Y × Stage.State n) : Signal n (Stage.Output n) :=
      stage kind p.1.1.1 p.1.1.2.1 t p.2 p.1.1.2.2.2.1 (p.1.1.2.2.2.2 + 1)
    have hk : Measurable k := ih.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
      (measurable_snd.prodMk (measurable_fst.fst.snd.snd.snd.fst.prodMk
        ((measurable_of_countable (fun c : ℕ ↦ c + 1)).comp measurable_fst.fst.snd.snd.snd.snd)))))
    let req (p : Y) : Signal n (Stage.Output n) := if (read p).1 = false then want p.2
      else (f p).elim (fun _ ↦ fail) (fun s ↦ k (p, s))
    have hreq : Measurable req := Measurable.ite (measurableSet_eq_fun hr.fst measurable_const)
      hw ((measurable_match measurable_const hk).comp (measurable_id.prodMk hfeed))
    exact (measurable_match hreq hf).comp (measurable_id.prodMk hcmd)

private def Family {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    (p : X → Parser n α) : Prop :=
  Measurable (fun z : X × Input × ℕ ↦ p z.1 z.2.1 z.2.2)

private theorem Family.precomp {n : ℕ} {X Y α : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace α] {p : Y → Parser n α} (hp : Family p) {g : X → Y} (hg : Measurable g) :
    Family (fun x ↦ p (g x)) :=
  hp.comp ((hg.comp measurable_fst).prodMk measurable_snd)

private theorem Family.done {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    {a : X → α} (ha : Measurable a) : Family (fun x _ c ↦ (done c (a x) : Signal n α)) :=
  measurable_inr.comp (measurable_snd.snd.prodMk (ha.comp measurable_fst))

private theorem Family.bind {n : ℕ} {X α β : Type} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] {p : X → Parser n α} {k : X × α → Parser n β}
    (hp : Family p) (hk : Family k) : Family (fun x ↦ bind (p x) (fun a ↦ k (x, a))) := by
  let k' (z : (X × Input × ℕ) × (ℕ × α)) := k (z.1.1, z.2.2) z.1.2.1 z.2.1
  have h : Measurable k' := hk.comp ((measurable_fst.fst.prodMk measurable_snd.snd).prodMk
    (measurable_fst.snd.fst.prodMk measurable_snd.fst))
  exact measurable_bind hp h

private abbrev Problem (n : ℕ) := Finset (Agent n) × Interval

private theorem measurable_merge {n : ℕ} :
    Measurable (fun z : Finset (Agent n) × Allocation n × Allocation n ↦ merge z.1 z.2.1 z.2.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact Measurable.ite ((measurableSet_mem_finset i).preimage measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd.fst) ((measurable_pi_apply i).comp measurable_snd.snd)

private theorem after_measurable {n : ℕ} {rec : Problem n → Parser n (Allocation n)} (hr : Family rec) :
    Family (fun o : Stage.Output n ↦
      bind (rec (o.1, o.2.2.2.1)) fun a ↦ bind (rec (o.2.1, o.2.2.2.2)) fun b ↦
        fun _ c ↦ done c (merge o.1 a b)) := by
  let X := Stage.Output n
  let Y := Allocation n
  have hl : Family (fun o : X ↦ rec (o.1, o.2.2.2.1)) :=
    hr.precomp (measurable_fst.prodMk measurable_snd.snd.snd.fst)
  have hR : Family (fun p : X × Y ↦ rec (p.1.2.1, p.1.2.2.2.2)) :=
    hr.precomp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.snd.snd)
  have hm : Family (fun p : (X × Y) × Y ↦ fun _ c ↦ (done c (merge p.1.1.1 p.1.2 p.2) : Signal n Y)) :=
    Family.done (measurable_merge.comp (measurable_fst.fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  exact Family.bind hl (Family.bind hR hm)

set_option maxHeartbeats 2000000 in
theorem measurable_parse {n : ℕ} (kind : Kind) (d : ℕ) :
    Family (fun p : Problem n ↦ parse kind d p.1 p.2) := by
  have he : Measurable (fun p : Problem n ↦ entryState p.1 p.2) := by
    have hm : Measurable (fun p : Problem n ↦ fun _ : Agent n ↦ p.2.1) :=
      Measurable.of_eval (fun _ ↦ measurable_snd.fst)
    exact measurable_inl.comp (measurable_fst.prodMk hm)
  have hstage : Family (fun p : Problem n ↦ stage kind p.1 p.2 (2*n) (entryState p.1 p.2)) := by
    exact (measurable_stage kind _).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
      ((he.comp measurable_fst).prodMk measurable_snd)))
  have hsingle : Family (fun p : Problem n ↦ fun _ c ↦
      (done c (fun _ : Agent n ↦ p.2) : Signal n (Allocation n))) :=
    Family.done (Measurable.of_eval (fun _ ↦ measurable_snd))
  have hm : Measurable (fun z : Problem n × Input × ℕ ↦ z.1.1.card) :=
    (measurable_of_countable (fun roster : Finset (Agent n) ↦ roster.card)).comp
      measurable_fst.fst
  have hc : MeasurableSet {z : Problem n × Input × ℕ | z.1.1.card = 1} :=
    measurableSet_eq_fun hm measurable_const
  induction d with
  | zero =>
    unfold Family at hsingle ⊢
    simp only [parse]
    exact Measurable.ite hc hsingle measurable_const
  | succ d ih =>
    have h := Family.bind hstage ((after_measurable ih).precomp measurable_snd)
    unfold Family at h hsingle ⊢
    simp only [parse]
    exact Measurable.ite hc hsingle h

private theorem measurable_decode {n : ℕ} : Measurable (@decode n) := by
  exact ((measurable_const.prodMk (measurable_const.prodMk
    (measurable_snd.prodMk measurable_const)))).sumElim
    ((measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_snd))).sumElim measurable_const)

/-- Ignore exactly the frozen prefix. Production histories store newest events first. -/
def snapshot {n : ℕ} (startSize : ℕ) (h : History n) : Input :=
  fun t ↦ if ht : t < h.1 - startSize then
    decode (h.2 ⟨h.1 - startSize - 1 - t, by omega⟩)
  else absent

private theorem measurable_sigmaMk {ι : Type} {X : ι → Type} [m : ∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (@Sigma.mk ι X i) :=
  Measurable.of_le_map (iInf_le (fun j ↦ (m j).map (Sigma.mk j)) i)

private theorem measurable_of_measurable_sigmaMk {ι Y : Type} {X : ι → Type}
    [m : ∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] {f : Sigma X → Y}
    (hf : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f :=
  Measurable.of_comap_le (le_iInf fun i ↦ MeasurableSpace.comap_le_iff_le_map.2 (hf i))

private theorem measurable_snapshot {n : ℕ} :
    Measurable (fun p : ℕ × History n ↦ snapshot p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro start
  apply Measurable.of_eval
  intro t
  apply measurable_of_measurable_sigmaMk
  intro m
  change Measurable (fun xs : Fin m → Event n ↦ if ht : t < m - start then
    decode (xs ⟨m - start - 1 - t, by omega⟩) else absent)
  by_cases ht : t < m - start
  · simp only [dite_eq_left ht]
    exact measurable_decode.comp (measurable_pi_apply _)
  · simp only [dite_eq_right ht]
    exact measurable_const

private def toStep {n : ℕ} (roster : Finset (Agent n)) : Signal n (Allocation n) → Step n :=
  Sum.elim (Sum.elim Sum.inl (fun _ ↦ .inr (.inr ⟨0, Fin.elim0⟩)))
    (fun x ↦ .inr (.inr (toDivision roster x.2)))

private theorem measurable_toDivision {n : ℕ} (roster : Finset (Agent n)) :
    Measurable (toDivision roster) := by
  apply (measurable_sigmaMk _).comp
  exact Measurable.of_eval fun _ ↦ measurable_const.prodMk (measurable_pi_apply _)

private theorem measurable_toStep {n : ℕ} (roster : Finset (Agent n)) : Measurable (toStep roster) :=
  (measurable_inl.sumElim measurable_const).sumElim
    (measurable_inr.comp (measurable_inr.comp ((measurable_toDivision roster).comp measurable_snd)))

/-- Only the starting length and visible events after that length are read. -/
def next {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (hist : History n × History n) : Step n :=
  toStep roster (parse kind (Nat.clog 2 roster.card) roster I (snapshot hist.1.1 hist.2) 0)

theorem measurable_next {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval) :
    Measurable (next kind roster I) := by
  have hs : Measurable (fun p : History n ↦ p.1) :=
    measurable_of_measurable_sigmaMk fun _ ↦ measurable_const
  have hf : Measurable (fun hist : History n × History n ↦ snapshot hist.1.1 hist.2) :=
    measurable_snapshot.comp ((hs.comp measurable_fst).prodMk measurable_snd)
  have hp := measurable_parse (n := n) kind (Nat.clog 2 roster.card)
  unfold Family at hp
  have h := hp.comp
    ((measurable_const (a := (roster, I))).prodMk (hf.prodMk (measurable_const (a := 0))))
  exact (measurable_toStep roster).comp h

def fromHistory {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (start : History n) : Protocol n where
  next h := next kind roster I (start, h)
  measurable_next := (measurable_next kind roster I).comp (measurable_const.prodMk measurable_id)


private def event {n : ℕ} (profile : Profile n) (policy : CutPolicy n) (f : Stage.Frame n) :
    Query n → Event n
  | .inl q => .inl (q, (profile q.1).eval q.2.1 q.2.2)
  | .inr q => .inr (.inl (q, policy.reply (f.2.2, q)))

private theorem issue_live {n : ℕ} (profile : Profile n) (policy : CutPolicy n) (f : Stage.Frame n)
    (q : Query n) : (issue profile policy f q).2.1 = f.2.1.push (event profile policy f q) := by
  cases q <;> rfl

private inductive Log {n : ℕ} (profile : Profile n) (policy : CutPolicy n) :
    List (Entry n) → Stage.Frame n → Stage.Frame n → Prop
  | nil (f) : Log profile policy [] f f
  | step {f g q xs} (legal : Stage.LegalQuery profile q)
      (tail : Log profile policy xs (issue profile policy f q) g) :
      Log profile policy ((q, decode (event profile policy f q)) :: xs) f g

private theorem Log.append {n : ℕ} {profile : Profile n} {policy : CutPolicy n} {f g h : Stage.Frame n}
    {xs ys : List (Entry n)} (l : Log profile policy xs f g) (r : Log profile policy ys g h) :
    Log profile policy (xs ++ ys) f h := by
  induction l with
  | nil => exact r
  | step legal _ ih => exact .step legal (ih r)

private theorem Log.trace {n : ℕ} {profile : Profile n} {policy : CutPolicy n}
    {f g : Stage.Frame n} {xs : List (Entry n)} (l : Log profile policy xs f g) :
    EvenPaz.Trace profile policy xs.length f g := by
  induction l with
  | nil => exact .nil _
  | step legal _ ih => exact .step legal ih

/-- An observation-only parser either requests the next public action or consumes its reply. -/
private inductive Handles {n : ℕ} {α : Type} : Parser n α → List (Entry n) → α → Prop
  | done {p a} (eq : ∀ u c, p u c = done c a) : Handles p [] a
  | ask {p k a e xs} (missing : ∀ u c, u c = absent → p u c = want e.1)
      (hit : ∀ u c, u c = e.2 → p u c = k u (c + 1)) (tail : Handles k xs a) :
      Handles p (e :: xs) a

private theorem Handles.andThen {n : ℕ} {α β : Type} {p : Parser n α} {k : α → Parser n β}
    {a : α} {b : β} {xs ys : List (Entry n)} (hp : Handles p xs a) (hk : Handles (k a) ys b) :
    Handles (bind p k) (xs ++ ys) b := by
  induction hp with
  | @done p a he =>
    rw [List.nil_append]
    have hh : bind p k = k a := by
      funext u c
      unfold bind
      rw [he u c]
      rfl
    exact hh.symm ▸ hk
  | ask hm hh _ ih =>
    exact .ask (fun u c h ↦ by simp [bind, hm u c h, want])
      (fun u c h ↦ by simp [bind, hh u c h]) (ih hk)

private theorem stage_drives {n : ℕ} {kind : Kind} {roster : Finset (Agent n)} {I : Interval}
    {profile : Profile n} {policy : CutPolicy n} {p : ℕ} {s t : Stage.Machine n}
    (h : Stage.Trace kind roster I profile policy p s t) {o : Stage.Output n}
    (hout : Stage.command kind roster I t.1 = .inr (.inr o)) :
    ∀ fuel, p ≤ fuel → ∃ xs, Log profile policy xs s.2 t.2 ∧
      Handles (stage kind roster I fuel s.1) xs o := by
  induction h with
  | nil s =>
    intro fuel _
    refine ⟨[], .nil _, .done fun u c ↦ ?_⟩
    rw [stage, hout]
    rfl
  | @step s t p q hcmd hlegal _ ih =>
    intro fuel hsize
    cases fuel with
    | zero => omega
    | succ b =>
      obtain ⟨xs, hlog, hp⟩ := ih hout b (by omega)
      let en : Entry n := (q, decode (event profile policy s.2 q))
      have he : (Stage.advance kind roster I profile policy s).2 = issue profile policy s.2 q := by
        cases q <;> rw [Stage.advance, hcmd] <;> rfl
      refine ⟨en :: xs, .step hlegal (he ▸ hlog), .ask ?_ ?_ hp⟩
      · intro u c hm
        rw [stage, hcmd]
        simp [en, hm, absent]
      · intro u c hh
        rw [stage, hcmd]
        cases q <;>
          simp [en, event, decode, evalReply, cutReply, hh, feed, Stage.advance, hcmd]

private theorem parse_drives {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (d : ℕ) (roster : Finset (Agent n)) (I : Interval)
    (f : Stage.Frame n) (hn : roster.Nonempty) (hab : I.1 ≤ I.2.1) (hd : roster.card ≤ 2 ^ d) :
    ∃ a g xs, execute kind profile policy d roster I f = some (a, g) ∧
      Log profile policy xs f g ∧ Handles (parse kind d roster I) xs a := by
  induction d generalizing roster I f with
  | zero =>
    have hc : roster.card = 1 := by
      have hp := Finset.card_pos.mpr hn
      simp only [pow_zero] at hd
      omega
    exact ⟨fun _ ↦ I, f, [], by simp [execute, hc], .nil _,
      .done fun u c ↦ by simp [parse, hc]⟩
  | succ d ih =>
    by_cases hc : roster.card = 1
    · exact ⟨fun _ ↦ I, f, [], by simp [execute, hc], .nil _,
        .done fun u c ↦ by simp [parse, hc]⟩
    have hm : 2 ≤ roster.card := by have hp := Finset.card_pos.mpr hn; omega
    obtain ⟨p, s, out, htrace, hrun, hcmd, hframe, hsplit⟩ :=
      Stage.stage_spec kind profile policy hlegal roster I hab hm f
    have hcard : roster.card ≤ n := by simpa using (Finset.card_le_univ roster)
    have hp : p ≤ 2 * n := hframe.2.2.2.2.trans (Nat.mul_le_mul_left _ hcard)
    obtain ⟨xs, hxlog, hxs⟩ := stage_drives htrace hcmd _ hp
    rcases out with ⟨left, right, x, L, R⟩
    obtain ⟨_, _, hcl, hcr, hx, hsp, _⟩ := hsplit
    have hsize := halfRosterFits hm hd
    have hnl : left.Nonempty := Finset.card_pos.mp (hcl ▸ hsize.1)
    have hnr : right.Nonempty := Finset.card_pos.mp (hcr ▸ hsize.2.1)
    have hLd : left.card ≤ 2 ^ d := hcl ▸ hsize.2.2.1
    have hRd : right.card ≤ 2 ^ d := hcr ▸ hsize.2.2.2
    have hLo : L.1 ≤ L.2.1 := by
      rw [show L = (splitInterval I x).1 from congrArg Prod.fst hsp]
      exact hx.1
    have hRo : R.1 ≤ R.2.1 := by
      rw [show R = (splitInterval I x).2 from congrArg Prod.snd hsp]
      exact hx.2
    obtain ⟨a, f₁, ys, h₁, hylog, hys⟩ := ih left L s.2 hnl hLo hLd
    obtain ⟨b, f₂, zs, h₂, hzlog, hzs⟩ := ih right R f₁ hnr hRo hRd
    refine ⟨merge left a b, f₂, xs ++ (ys ++ zs), ?_, hxlog.append (hylog.append hzlog), ?_⟩
    · simp [execute, hc, hrun, hcmd, h₁, h₂]
      rfl
    · have hpure : Handles (fun _ c ↦ (done c (merge left a b) : Signal n (Allocation n))) []
          (merge left a b) := .done fun _ _ ↦ rfl
      have hright := hzs.andThen (k := fun b' _ c ↦ done c (merge left a b')) hpure
      rw [List.append_nil] at hright
      have hleft := hys.andThen (k := fun a' ↦ bind (parse kind d right R) fun b' _ c ↦
        done c (merge left a' b')) hright
      have hall := hxs.andThen (k := fun o : Stage.Output n ↦
        bind (parse kind d o.1 o.2.2.2.1) fun a' ↦
          bind (parse kind d o.2.1 o.2.2.2.2) fun b' _ c ↦
            done c (merge o.1 a' b')) hleft
      have hparse : parse kind (d + 1) roster I =
          bind (stage kind roster I (2 * n) (Stage.initial roster I f).1) fun o ↦
            bind (parse kind d o.1 o.2.2.2.1) fun a' ↦
              bind (parse kind d o.2.1 o.2.2.2.2) fun b' _ c ↦
                done c (merge o.1 a' b') := by
        funext u c
        simp only [parse, ite_eq_right hc, Stage.initial, entryState]
      rwa [hparse]


theorem snapshot_push {n : ℕ} (base : ℕ) (h : History n) (e : Event n) (hb : base ≤ h.1) (t : ℕ) :
    snapshot base (h.push e) t = if t = h.1 - base then decode e else snapshot base h t := by
  rcases h with ⟨m, xs⟩
  change base ≤ m at hb
  change (if ht : t < m + 1 - base then
    decode (Fin.cons (α := fun _ ↦ Event n) e xs ⟨m + 1 - base - 1 - t, by omega⟩)
    else absent) = if t = m - base then decode e else
      if ht : t < m - base then decode (xs ⟨m - base - 1 - t, by omega⟩) else absent
  by_cases ht : t < m - base
  · have ht' : t < m + 1 - base := by omega
    simp only [dite_eq_left ht, dite_eq_left ht', ite_eq_right ht.ne]
    let i : Fin m := ⟨m - base - 1 - t, by omega⟩
    let j : Fin (m+1) := ⟨m + 1 - base - 1 - t, by omega⟩
    have hj : j = i.succ := Fin.ext (by dsimp [i, j]; omega)
    change decode (Fin.cons (α := fun _ ↦ Event n) e xs j) = decode (xs i)
    rw [hj, Fin.cons_succ]
  · by_cases he : t = m - base
    · have ht' : t < m + 1 - base := by omega
      simp only [dite_eq_left ht', ite_eq_left he]
      let j : Fin (m+1) := ⟨m + 1 - base - 1 - t, by omega⟩
      have hj : j = 0 := Fin.ext (by dsimp [j]; omega)
      change decode (Fin.cons (α := fun _ ↦ Event n) e xs j) = decode e
      rw [hj, Fin.cons_zero]
    · have ht' : ¬ t < m + 1 - base := by omega
      simp only [dite_eq_right ht, dite_eq_right ht', ite_eq_right he]

private def overlay (c : ℕ) (consumed u : Input) : Input :=
  fun t ↦ if t < c then consumed t else u t

private def At {n : ℕ} {α : Type} (root p : Parser n α) (base : ℕ) (h : History n) : Prop :=
  ∀ u, let c := h.1 - base
       let z := overlay c (snapshot base h) u
       root z 0 = p z c

private theorem At.now {n : ℕ} {α : Type} {root p : Parser n α} {base : ℕ} {h : History n}
    (ha : At root p base h) : root (snapshot base h) 0 = p (snapshot base h) (h.1-base) := by
  have he : overlay (h.1-base) (snapshot base h) (snapshot base h) = snapshot base h := by
    funext t
    simp [overlay]
  simpa only [he] using ha (snapshot base h)

private theorem At.push {n : ℕ} {α : Type} {root p k : Parser n α} {base : ℕ} {h : History n}
    (ha : At root p base h) (hb : base ≤ h.1) (e : Event n)
    (hit : ∀ u c, u c = decode e → p u c = k u (c+1)) : At root k base (h.push e) := by
  intro u
  let c := h.1-base
  have hc : (h.push e).1-base = c+1 := by change h.1+1-base = h.1-base+1; omega
  let new := overlay (c+1) (snapshot base (h.push e)) u
  have he : overlay c (snapshot base h) new = new := by
    funext t
    by_cases ht : t < c
    · have hts : t < c + 1 := by omega
      simp [overlay, new, ht, hts, snapshot_push base h e hb, show t ≠ h.1-base from ht.ne]
    · simp [overlay, ht]
  have hv : new c = decode e := by
    simp [new, overlay, snapshot_push base h e hb, c]
  simp only [hc]
  change root new 0 = k new (c+1)
  calc
    root new 0 = p new c := by
      have hprev := ha new
      change root (overlay c (snapshot base h) new) 0 =
        p (overlay c (snapshot base h) new) c at hprev
      rwa [he] at hprev
    _ = k new (c+1) := hit _ _ hv

private theorem drive {n : ℕ} {profile : Profile n} {policy : CutPolicy n} {root p : Parser n (Allocation n)}
    {a : Allocation n} {xs : List (Entry n)} (hp : Handles p xs a) (controller : Protocol n)
    (roster : Finset (Agent n)) (base : ℕ)
    (hc : ∀ h, controller.next h = toStep roster (root (snapshot base h) 0)) :
    ∀ f g, Log profile policy xs f g → base ≤ f.2.1.1 → At root p base f.2.1 →
      EvenPaz.ControlledTrace controller profile policy xs.length f g ∧
      controller.next g.2.1 = .inr (.inr (toDivision roster a)) := by
  induction hp with
  | done hd =>
    intro f g hlog _ ha
    cases hlog
    refine ⟨.nil _, ?_⟩
    rw [hc, ha.now, hd]
    rfl
  | @ask p k a en xs hm hh _ ih =>
    intro f g hlog hb ha
    cases hlog with
    | @step f g q xs hlegal htail =>
      have hq : controller.next f.2.1 = .inl q := by
        rw [hc, ha.now, hm _ _ (by simp [snapshot])]
        rfl
      let e := event profile policy f q
      have he : At root k base (issue profile policy f q).2.1 := by
        rw [issue_live]
        exact ha.push hb e hh
      have hb' : base ≤ (issue profile policy f q).2.1.1 := by
        rw [issue_live]
        change base ≤ f.2.1.1 + 1
        omega
      obtain ⟨ht, hr⟩ := ih _ _ htail hb' he
      exact ⟨.step hq hlegal ht, hr⟩

private theorem runFrom_shift {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (s : RunState n) (t : ℕ) : p.runFrom profile policy seed s (t+1) =
      p.runFrom profile policy seed (p.advance profile policy seed s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change p.advance profile policy seed (p.runFrom profile policy seed s (t+1)) =
      p.advance profile policy seed (p.runFrom profile policy seed (p.advance profile policy seed s) t)
    rw [ih]

private theorem legal_reachable {n : ℕ} {p : Protocol n} {profile : Profile n} {policy : CutPolicy n}
    {paid : ℕ} {f g : Stage.Frame n}
    (hc : EvenPaz.ControlledTrace p profile policy paid f g) (D : Division n)
    (hout : p.next g.2.1 = .inr (.inr D)) (seed : Seed) (draws : ℕ) :
    ∀ t h tr d, p.runFrom profile policy seed (.running f.2.1 f.2.2 draws) t = .running h tr d →
      (∃ q, p.next h = .inl q ∧ Stage.LegalQuery profile q) ∨ p.next h = .inr (.inr D) := by
  induction hc with
  | nil f =>
    intro t h tr d hr
    cases t with
    | zero =>
      change RunState.running f.2.1 f.2.2 draws = .running h tr d at hr
      cases hr
      exact Or.inr hout
    | succ t =>
      have h₁ : p.runFrom profile policy seed (.running f.2.1 f.2.2 draws) 1 =
          .returned f.2.1 D f.2.2.1 := by simp [Protocol.runFrom, Protocol.advance, hout]
      have h₂ := Replay.runFrom_return_absorbing p profile policy seed _ h₁
        (show 1 ≤ t + 1 by omega)
      rw [h₂] at hr
      cases hr
  | @step f g q t hq hl _ ih =>
    intro j h tr d hr
    cases j with
    | zero =>
      change RunState.running f.2.1 f.2.2 draws = .running h tr d at hr
      cases hr
      exact Or.inl ⟨q, hq, hl⟩
    | succ j =>
      rw [runFrom_shift, EvenPaz.advance_of_issue p profile policy seed draws _ _ hq] at hr
      exact ih hout j h tr d hr

/-- Exact replay agreement at an arbitrary history entry and oracle transcript. -/
theorem evenPazOn_spec {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (I : Interval)
    (hn : roster.Nonempty) (hab : I.1 ≤ I.2.1) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (start : History n) (transcript : QueryHistory n)
    (seed : Seed) (draws : ℕ) :
    let p := fromHistory kind roster I start
    let f : Stage.Frame n := (start, start, transcript)
    ∃ D g paid, EvenPaz.runOn kind profile policy roster I f = some (D, g) ∧
      EvenPaz.ControlledTrace p profile policy paid f g ∧
      p.runFrom profile policy seed (.running start transcript draws) (paid + 1) =
        .returned g.2.1 D (transcript.1 + paid) ∧
      paid ≤ budget roster.card ∧ EvenPaz.DivisionSpec kind profile roster I D ∧
      ∀ t h tr d, p.runFrom profile policy seed (.running start transcript draws) t =
        .running h tr d → (∃ q, p.next h = .inl q ∧ Stage.LegalQuery profile q) ∨
          p.next h = .inr (.inr D) := by
  dsimp only
  let f : Stage.Frame n := (start, start, transcript)
  let d := Nat.clog 2 roster.card
  obtain ⟨a, g, xs, hrun, hl, hh⟩ := parse_drives kind profile policy hlegal d roster I f hn hab
    (Nat.le_pow_clog (by decide) _)
  obtain ⟨a', g', paid, hrun', ht, hb, ha⟩ := EvenPaz.run_spec kind profile policy hlegal roster I f hn hab
  change execute kind profile policy d roster I f = some (a', g') at hrun'
  rw [hrun] at hrun'
  injection hrun' with hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  let p := fromHistory kind roster I start
  have hentry : At (parse kind d roster I) (parse kind d roster I) start.1 start := by
    intro _
    simp
  obtain ⟨hct, hreturn⟩ := drive hh p roster start.1 (fun _ ↦ rfl) f g hl le_rfl hentry
  have hlen : xs.length = paid := by have h₁ := hl.trace.frame.2.2; have h₂ := ht.frame.2.2; omega
  have hcount : g.2.2.1 = transcript.1 + paid := ht.frame.2.2
  have hdone := hct.returned seed draws _ hreturn
  rw [hlen, hcount] at hdone
  rw [hlen] at hct
  have hon : EvenPaz.run kind profile policy roster I f = some (a, g) := hrun
  have hout : EvenPaz.runOn kind profile policy roster I f = some (toDivision roster a, g) := by
    unfold EvenPaz.runOn
    rw [hon]
    rfl
  exact ⟨toDivision roster a, g, paid, hout, hct, hdone, hb,
    EvenPaz.toDivision_spec kind profile roster I a ha, legal_reachable hct _ hreturn seed draws⟩

end FairDivision.Cake.Fallback.EvenPazController
