import FairDivision.Cake.Protocol.LegalCutPolicy
import FairDivision.Cake.Protocol.Replay

/-!
# Finite Robertson–Webb transcript extension

A recorded cut answer is keyed by the preceding query history and the current
request. A finite consistent log can be overlaid on a legal measurable policy.
Use the existing leftmost policy on every other history and preserve each
prefix with the existing history-only runner.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.TranscriptExtension

open MeasureTheory Set

variable {n : ℕ}

def IsDeterministic (p : Protocol n) : Prop :=
  ∀ h, p.next h ≠ .inr (.inl ())

def deterministicSeed : Seed := fun _ => 0

abbrev CutKey (n : ℕ) := QueryHistory n × CutQuery n
abbrev CutRecord (n : ℕ) := CutKey n × Point

def ConsistentCutRecords (records : List (CutRecord n)) : Prop :=
  ∀ ⦃key y z⦄, (key, y) ∈ records → (key, z) ∈ records → y = z

def ValidCutRecords (profile : Profile n) (records : List (CutRecord n)) : Prop :=
  ∀ record ∈ records, record.1.2.Answers profile record.2

def cutOverride (base : CutPolicy n) (records : List (CutRecord n)) (key : CutKey n) : Point := by
  classical
  exact (((records.find? fun record => decide (record.1 = key)).map Prod.snd).getD (base.reply key))

private theorem measurable_queryHistory_singleton (h : QueryHistory n) :
    MeasurableSet ({h} : Set (QueryHistory n)) := by
  classical
  let : MeasurableSingletonClass (QueryEvent n) := ⟨fun e => by
    cases e with
    | inl r => simpa only [Set.image_singleton] using (measurableSet_singleton r).inl_image
    | inr r => simpa only [Set.image_singleton] using (measurableSet_singleton r).inr_image⟩
  rcases h with ⟨k, events⟩
  change MeasurableSet[⨅ j : ℕ, _] ({⟨k, events⟩} : Set (QueryHistory n))
  refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
  change MeasurableSet ((@Sigma.mk ℕ (fun i => Fin i → QueryEvent n) j) ⁻¹' {⟨k, events⟩})
  by_cases he : j = k
  · subst j
    have hs : (@Sigma.mk ℕ (fun i => Fin i → QueryEvent n) k) ⁻¹' {⟨k, events⟩} =
        {events} := by ext e; simp
    rw [hs]
    exact measurableSet_singleton events
  · have hs : (@Sigma.mk ℕ (fun i => Fin i → QueryEvent n) j) ⁻¹' {⟨k, events⟩} =
        ∅ := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      exact he (congrArg Sigma.fst h)
    rw [hs]
    exact MeasurableSet.empty

private theorem measurable_cutKey_singleton (key : CutKey n) :
    MeasurableSet ({key} : Set (CutKey n)) := by
  rcases key with ⟨h, req⟩
  rw [← Set.singleton_prod_singleton]
  exact (measurable_queryHistory_singleton h).prod (measurableSet_singleton req)

theorem cutOverride_measurable (base : CutPolicy n) (records : List (CutRecord n)) :
    Measurable (cutOverride base records) := by
  classical
  induction records with
  | nil => exact base.measurable_reply
  | cons record records ih =>
    have hp : MeasurableSet {key : CutKey n | record.1 = key} := by
      simpa [eq_comm] using measurable_cutKey_singleton record.1
    have he : cutOverride base (record :: records) =
        fun key => if record.1 = key then record.2 else cutOverride base records key := by
      funext key
      by_cases h : record.1 = key <;> simp [cutOverride, h]
    rw [he]
    exact Measurable.ite hp measurable_const ih

def overridePolicy (base : CutPolicy n) (records : List (CutRecord n)) : CutPolicy n :=
  ⟨cutOverride base records, cutOverride_measurable base records⟩

theorem overridePolicy_legal (profile : Profile n) (base : CutPolicy n)
    (hbase : base.Legal profile) (records : List (CutRecord n))
    (hvalid : ValidCutRecords profile records) : (overridePolicy base records).Legal profile := by
  classical
  intro h q hq
  change q.Answers profile (cutOverride base records (h, q))
  generalize hf : records.find? (fun record => decide (record.1 = (h, q))) = answer
  unfold cutOverride
  rw [hf]
  cases answer with
  | none => exact hbase h q hq
  | some record =>
    have hk : record.1 = (h, q) := by simpa only [decide_eq_true_eq] using List.find?_some hf
    have ha := hvalid record (List.mem_of_find?_eq_some hf)
    simpa [hk] using ha

theorem overridePolicy_agrees (base : CutPolicy n) (records : List (CutRecord n))
    (hc : ConsistentCutRecords records) {key : CutKey n} {y : Point}
    (hy : (key, y) ∈ records) : (overridePolicy base records).reply key = y := by
  classical
  change cutOverride base records key = y
  obtain ⟨record, hf⟩ : ∃ record, records.find?
      (fun record => decide (record.1 = key)) = some record := by
    cases h : records.find? (fun record => decide (record.1 = key)) with
    | some record => exact ⟨record, rfl⟩
    | none => exact False.elim ((List.find?_eq_none.mp h) (key, y) hy (by simp))
  have hk : record.1 = key := by simpa only [decide_eq_true_eq] using List.find?_some hf
  have hm : (key, record.2) ∈ records := by
    have hr := List.mem_of_find?_eq_some hf
    rw [← hk, Prod.eta]
    exact hr
  simp [cutOverride, hf, hc hm hy]

def toProtocolEvent : QueryEvent n → Event n
  | .inl rep => .inl rep
  | .inr rep => .inr (.inl rep)

def nextQueryStep : QueryEvent n → Step n
  | .inl (req, _) => .inl (.inl req)
  | .inr (req, _) => .inl (.inr req)

/-- The list is chronological. The model's push records the newest reply first. -/
def observedQueryHistory (events : List (QueryEvent n)) : QueryHistory n :=
  events.foldl QueryHistory.push QueryHistory.empty

def observedProtocolHistory (events : List (QueryEvent n)) : History n :=
  events.foldl (fun h e => h.push (toProtocolEvent e)) History.empty

def cutRecordsFrom : QueryHistory n → List (QueryEvent n) → List (CutRecord n)
  | _, [] => []
  | h, e :: rest =>
    let later := cutRecordsFrom (h.push e) rest
    match e with
    | .inl _ => later
    | .inr (req, y) => ((h, req), y) :: later

def observedCutRecords (events : List (QueryEvent n)) : List (CutRecord n) :=
  cutRecordsFrom QueryHistory.empty events

def EventCompatible (profile : Profile n) : QueryEvent n → Prop
  | .inl (req, answer) =>
    req.2.1 ≤ req.2.2 ∧ (profile req.1).eval req.2.1 req.2.2 = answer
  | .inr (req, answer) => req.Answers profile answer

def Compatible (profile : Profile n) (events : List (QueryEvent n)) : Prop :=
  ∀ e ∈ events, EventCompatible profile e

def Follows (p : Protocol n) (events : List (QueryEvent n)) : Prop :=
  ∀ (k : ℕ) (hk : k < events.length),
    p.next (observedProtocolHistory (events.take k)) = nextQueryStep events[k]

theorem follows_append_event (p : Protocol n) (events : List (QueryEvent n)) (e : QueryEvent n)
    (h : Follows p events) (he : p.next (observedProtocolHistory events) = nextQueryStep e) :
    Follows p (events ++ [e]) := by
  intro k hk
  by_cases hlt : k < events.length
  · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact h k hlt
  · have hk' : k = events.length := by simp at hk; omega
    subst k
    rw [List.take_left, List.getElem_append_right (Nat.le_refl _)]
    simpa using he

theorem observedCutRecords_consistent (events : List (QueryEvent n)) :
    ConsistentCutRecords (observedCutRecords events) := by
  have hsize (h : QueryHistory n) (es : List (QueryEvent n)) :
      ∀ record ∈ cutRecordsFrom h es, h.1 ≤ record.1.1.1 := by
    induction es generalizing h with
    | nil => simp [cutRecordsFrom]
    | cons e es ih =>
      intro record hr
      cases e with
      | inl ev =>
        exact (Nat.le_succ h.1).trans (ih _ _ hr)
      | inr ev =>
        rcases ev with ⟨req, y⟩
        simp only [cutRecordsFrom, List.mem_cons] at hr
        rcases hr with he | hr
        · subst record
          exact le_rfl
        · exact (Nat.le_succ h.1).trans (ih _ _ hr)
  have hconsistent (h : QueryHistory n) (es : List (QueryEvent n)) :
      ConsistentCutRecords (cutRecordsFrom h es) := by
    induction es generalizing h with
    | nil => simp [cutRecordsFrom, ConsistentCutRecords]
    | cons e es ih =>
      cases e with
      | inl ev => exact ih _
      | inr ev =>
        rcases ev with ⟨req, reply⟩
        intro key y z hy hz
        simp only [cutRecordsFrom, List.mem_cons] at hy hz
        rcases hy with hy | hy <;> rcases hz with hz | hz
        · exact congrArg Prod.snd (hy.trans hz.symm)
        · have hky := congrArg (fun r : CutRecord n => r.1.1.1) hy
          have hlt := hsize (h.push (.inr (req, reply))) es _ hz
          change h.1 + 1 ≤ key.1.1 at hlt
          change key.1.1 = h.1 at hky
          omega
        · have hkz := congrArg (fun r : CutRecord n => r.1.1.1) hz
          have hlt := hsize (h.push (.inr (req, reply))) es _ hy
          change h.1 + 1 ≤ key.1.1 at hlt
          change key.1.1 = h.1 at hkz
          omega
        · exact ih _ hy hz
  exact hconsistent _ events

theorem observedCutRecords_valid (profile : Profile n) (events : List (QueryEvent n))
    (h : Compatible profile events) : ValidCutRecords profile (observedCutRecords events) := by
  have hv (init : QueryHistory n) (es : List (QueryEvent n)) :
      Compatible profile es → ValidCutRecords profile (cutRecordsFrom init es) := by
    induction es generalizing init with
    | nil => simp [cutRecordsFrom, ValidCutRecords]
    | cons e es ih =>
      intro he
      have htail : Compatible profile es := fun ev hev => he ev (List.mem_cons_of_mem _ hev)
      cases e with
      | inl ev => exact ih _ htail
      | inr ev =>
        rcases ev with ⟨q, y⟩
        intro record hr
        simp only [cutRecordsFrom, List.mem_cons] at hr
        rcases hr with heq | hr
        · subst record
          exact he _ (List.mem_cons_self ..)
        · exact ih _ htail _ hr
  exact hv _ events h

private theorem cutRecord_mem_of_getElem (init : QueryHistory n) (events : List (QueryEvent n))
    {k : ℕ} (hk : k < events.length) {req : CutQuery n} {y : Point}
    (he : events[k] = .inr (req, y)) :
    ((events.take k |>.foldl QueryHistory.push init, req), y) ∈ cutRecordsFrom init events := by
  induction events generalizing init k with
  | nil => simp at hk
  | cons e es ih =>
    cases k with
    | zero =>
      change e = .inr (req, y) at he
      subst e
      exact List.mem_cons_self ..
    | succ k =>
      have hk' : k < es.length := Nat.lt_of_succ_lt_succ hk
      have he' : es[k] = .inr (req, y) := he
      have hmem := ih (init.push e) hk' he'
      cases e with
      | inl rep => exact hmem
      | inr rep =>
        rcases rep with ⟨q, z⟩
        exact List.mem_cons_of_mem _ hmem

theorem observedQueryHistory_size (events : List (QueryEvent n)) :
    (observedQueryHistory events).1 = events.length := by
  have hcount (init : QueryHistory n) (es : List (QueryEvent n)) :
      (es.foldl QueryHistory.push init).1 = init.1 + es.length := by
    induction es generalizing init with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons, ih]
      change init.1 + 1 + es.length = init.1 + (es.length + 1)
      omega
  simpa [observedQueryHistory, QueryHistory.empty] using hcount QueryHistory.empty events

theorem exists_replay_policy (p : Protocol n) (profile : Profile n) (events : List (QueryEvent n))
    (hfollows : Follows p events) (hcompatible : Compatible profile events) :
    ∃ policy : CutPolicy n, policy.Legal profile ∧
      (∀ record ∈ observedCutRecords events, policy.reply record.1 = record.2) ∧
      ∀ (seed : Seed) (t : ℕ), t ≤ events.length →
        p.run profile policy seed t =
          .running (observedProtocolHistory (events.take t))
            (observedQueryHistory (events.take t)) 0 := by
  obtain ⟨base, hbase⟩ := Replay.exists_legal_cutPolicy profile
  let policy := overridePolicy base (observedCutRecords events)
  have hagree : ∀ record ∈ observedCutRecords events, policy.reply record.1 = record.2 := by
    rintro ⟨key, y⟩ hr
    exact overridePolicy_agrees base _ (observedCutRecords_consistent events) hr
  refine ⟨policy, overridePolicy_legal profile base hbase _
    (observedCutRecords_valid profile events hcompatible), hagree, ?_⟩
  intro seed t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hlt : t < events.length := ht
    have hstep := hfollows t hlt
    have hvalid := hcompatible events[t] (List.getElem_mem hlt)
    rw [List.take_succ_eq_append_getElem hlt]
    simp only [observedProtocolHistory, observedQueryHistory, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change p.advance profile policy seed (p.run profile policy seed t) = _
    rw [ih hlt.le]
    simp only [Protocol.advance]
    cases he : events[t] with
    | inl rep =>
      rcases rep with ⟨req, answer⟩
      rw [he] at hstep hvalid
      dsimp [nextQueryStep] at hstep
      rw [hstep]
      simp only [observedProtocolHistory, observedQueryHistory, toProtocolEvent, hvalid.2]
    | inr rep =>
      rcases rep with ⟨req, answer⟩
      rw [he] at hstep
      dsimp [nextQueryStep] at hstep
      rw [hstep]
      have hr := hagree _ (cutRecord_mem_of_getElem QueryHistory.empty events hlt he)
      change policy.reply (observedQueryHistory (events.take t), req) = answer at hr
      simp only [observedQueryHistory] at hr
      simp only [observedProtocolHistory, observedQueryHistory, toProtocolEvent, hr]

theorem exists_replay_return_policy (p : Protocol n) (profile : Profile n)
    (events : List (QueryEvent n)) (D : Division n) (hfollows : Follows p events)
    (hcompatible : Compatible profile events)
    (hret : p.next (observedProtocolHistory events) = .inr (.inr D)) :
    ∃ policy : CutPolicy n, policy.Legal profile ∧
      ∀ seed : Seed, p.run profile policy seed (events.length + 1) =
        .returned (observedProtocolHistory events) D events.length := by
  obtain ⟨policy, hlegal, _, hrun⟩ := exists_replay_policy p profile events hfollows hcompatible
  refine ⟨policy, hlegal, fun seed => ?_⟩
  change p.advance profile policy seed (p.run profile policy seed events.length) = _
  rw [hrun seed _ le_rfl, List.take_length]
  simp [Protocol.advance, hret, observedQueryHistory_size]

end FairDivision.Cake.TranscriptExtension
