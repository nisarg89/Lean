import CutEvalTradeoff.Statements
import FairDivision.Cake.Protocol.TranscriptExtension
import FairDivision.Cake.RobertsonWebb.LedgerAdversary

/-! Finite transcripts and measurable policy extension for arbitrary deterministic controllers. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.RobertsonWebb.History

theorem cutCount_add_evalCount {Agent : Type*} (h : History Agent) :
    cutCount h + evalCount h = h.length := by
  induction h with
  | nil => rfl
  | cons entry tail ih =>
    cases entry with
    | mk query reply =>
      cases query <;> simp [cutCount, evalCount, Query.isCut] at ih ⊢ <;> omega

end FairDivision.Cake.RobertsonWebb.History

namespace CutEvalTradeoff

open FairDivision.Cake MeasureTheory Set
open scoped ENNReal

section Replay

variable {n : ℕ}

/-- The controller asks each recorded query on the corresponding prior history.
The entries are newest first, as in the deterministic Robertson–Webb model. -/
inductive DetFollows (p : DetProtocol n) : DetHistory n → Prop where
  | nil : DetFollows p []
  | cons {h : DetHistory n} {query : RobertsonWebb.Query (Agent n)}
      (reply : query.Reply) : DetFollows p h → p h = .inl query →
        DetFollows p (⟨query, reply⟩ :: h)

/-- Only actual cut points are included in an admissible transcript. -/
def SuccessfulHistory (h : DetHistory n) : Prop :=
  ∀ i a amount, (⟨.cut i a amount, none⟩ :
    Sigma (RobertsonWebb.Query.Reply (Agent := Agent n))) ∉ h

theorem normalized_of_total_eq_one (μ : CakeMeasure) (h : μ.total = 1) :
    μ.measure univ = 1 := by
  have finite : μ.measure univ ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal finite]
  change ENNReal.ofReal μ.total = 1
  simp [h]

def normalizedProfileOf (profile : Profile n) (h : ∀ i, (profile i).total = 1) :
    NormalizedProfile n :=
  fun i => ⟨profile i, normalized_of_total_eq_one (profile i) (h i)⟩

theorem exact_iff_proportional (profile : NormalizedProfile n) (D : Division n)
    (kind : Kind) : ApproxProportional 0 D kind profile ↔
      D.Proportional kind (cakeProfile profile) := by
  have total (i : Agent n) : (cakeProfile profile i).total = 1 := by
    have norm : (cakeProfile profile i).measure univ = 1 := (profile i).normalized
    simp [CakeMeasure.total, Measure.real, norm]
  cases kind <;> simp [ApproxProportional, Division.Proportional, total]

theorem detOracle_valid (profile : NormalizedProfile n) (policy : CutPolicy n)
    (legal : policy.Legal (cakeProfile profile)) : (detOracle profile policy).Valid profile := by
  intro h q
  cases q with
  | eval => rfl
  | cut i a amount =>
    classical
    have feasible : (∃ r, RobertsonWebb.IsCut profile i a amount r) ↔
        CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) := by
      rw [RobertsonWebb.Query.cut_feasible_iff]
      have endpoint := Valuation.value_coe_eq_eval (profile i) a (1 : Point)
      change (profile i).value a 1 = (profile i).toCakeMeasure.eval a 1 at endpoint
      simp only [CutQuery.Feasible, cakeProfile, endpoint]
    by_cases hq : CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile)
    · simpa [detOracle, hq, RobertsonWebb.Query.Valid, RobertsonWebb.IsCut, cakeProfile,
        Valuation.value_coe_eq_eval, CutQuery.Answers] using legal (detTranscript h) (i, a, amount) hq
    · simpa [detOracle, hq, RobertsonWebb.Query.Valid] using (mt feasible.mp hq)

theorem detTranscript_eq_observed (h : DetHistory n) :
    detTranscript h = TranscriptExtension.observedQueryHistory (detEvents h).reverse := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases event : detEvent e <;>
      simp [detTranscript, event, ih, detEvents, List.reverse_cons,
        TranscriptExtension.observedQueryHistory, List.foldl_append]

theorem detEvents_length (h : DetHistory n) (successful : SuccessfulHistory h) :
    (detEvents h).length = h.length := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have tail : SuccessfulHistory h := fun i a t notFound =>
      successful i a t (List.mem_cons_of_mem e notFound)
    cases e with
    | mk q reply =>
      cases q with
      | eval =>
        simpa only [detEvents, List.filterMap_cons, detEvent, List.length_cons] using
          congrArg Nat.succ (ih tail)
      | cut i a t =>
        cases reply with
        | none => exact (successful i a t (List.mem_cons_self ..)).elim
        | some =>
          simpa only [detEvents, List.filterMap_cons, detEvent, List.length_cons] using
            congrArg Nat.succ (ih tail)

private theorem detEvents_compatible (profile : NormalizedProfile n) (h : DetHistory n)
    (legal : RobertsonWebb.Legal profile h) :
    TranscriptExtension.Compatible (cakeProfile profile) (detEvents h).reverse := by
  intro e he
  have he' : e ∈ h.filterMap detEvent := List.mem_reverse.mp he
  obtain ⟨⟨q, answer⟩, mem, eq⟩ := List.mem_filterMap.mp he'
  have valid := legal ⟨q, answer⟩ mem
  cases q with
  | eval i a b ordered =>
    cases Option.some.inj eq
    refine ⟨ordered, ?_⟩
    change (profile i).toCakeMeasure.eval a b = (answer : ℝ)
    rw [← (profile i).value_coe_eq_eval a b]
    exact Eq.symm (show (answer : ℝ) = (profile i).value a b from valid)
  | cut i a amount =>
    cases answer with
    | none => simp [detEvent] at eq
    | some y =>
      cases Option.some.inj eq
      simpa [TranscriptExtension.EventCompatible, RobertsonWebb.Query.Valid,
        RobertsonWebb.IsCut, Valuation.value_coe_eq_eval, cakeProfile, CutQuery.Answers] using valid

private theorem cutRecordsFrom_append (init : QueryHistory n)
    (earlier later : List (QueryEvent n)) :
    TranscriptExtension.cutRecordsFrom init (earlier ++ later) =
      TranscriptExtension.cutRecordsFrom init earlier ++
        TranscriptExtension.cutRecordsFrom (earlier.foldl QueryHistory.push init) later := by
  induction earlier generalizing init with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | inl => simp [TranscriptExtension.cutRecordsFrom, ih]
    | inr event =>
      rcases event with ⟨req, reply⟩
      simp [TranscriptExtension.cutRecordsFrom, ih]

private def PolicyMatches (policy : CutPolicy n) : DetHistory n → Prop
  | [] => True
  | ⟨.cut i a amount, some y⟩ :: h =>
    policy.reply (detTranscript h, i, a, amount) = y ∧ PolicyMatches policy h
  | _ :: h => PolicyMatches policy h

private theorem policyMatches_of_agrees (policy : CutPolicy n) (h : DetHistory n)
    (agrees : ∀ record ∈ TranscriptExtension.observedCutRecords (detEvents h).reverse,
      policy.reply record.1 = record.2) : PolicyMatches policy h := by
  induction h with
  | nil => trivial
  | cons entry h ih =>
    have fold : detEvents (entry :: h) = (detEvent entry).toList ++ detEvents h := by
      cases hh : detEvent entry <;> simp [detEvents, hh]
    rw [fold, List.reverse_append] at agrees
    simp only [TranscriptExtension.observedCutRecords, cutRecordsFrom_append] at agrees
    have tail : PolicyMatches policy h := ih (fun record mem =>
      agrees record (List.mem_append_left _ mem))
    rcases entry with ⟨q, reply⟩
    cases q with
    | eval => exact tail
    | cut i a amount =>
      cases reply with
      | none => exact tail
      | some y =>
        refine ⟨?_, tail⟩
        have record : ((detTranscript h, (i, a, amount)), y) ∈
            TranscriptExtension.cutRecordsFrom
              ((detEvents h).reverse.foldl QueryHistory.push QueryHistory.empty)
              (detEvent ⟨.cut i a amount, some y⟩).toList.reverse := by
          rw [detTranscript_eq_observed]
          exact List.mem_cons_self ..
        exact agrees _ (List.mem_append_right _ record)

private theorem detRun_of_followed_matches (p : DetProtocol n)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (h : DetHistory n)
    (follows : DetFollows p h) (legal : RobertsonWebb.Legal profile h)
    (successful : SuccessfulHistory h) (agreesAt : PolicyMatches policy h) :
    DetRun p profile policy h := by
  induction follows with
  | nil => exact ⟨0, rfl⟩
  | @cons history q reply followed issued ih =>
    have tailLegal : RobertsonWebb.Legal profile history :=
      fun entry mem => legal entry (List.mem_cons_of_mem _ mem)
    have tailSuccessful : SuccessfulHistory history :=
      fun i a amount mem => successful i a amount (List.mem_cons_of_mem _ mem)
    have valid := legal ⟨q, reply⟩ (List.mem_cons_self ..)
    have matched : detOracle profile policy history q = reply := by
      cases q with
      | eval => exact valid.symm
      | cut i a amount =>
        cases reply with
        | none => exact (successful i a amount (List.mem_cons_self ..)).elim
        | some y =>
          have answer : CutQuery.Answers (n := n) (i, a, amount) (cakeProfile profile) y := by
            simpa [RobertsonWebb.Query.Valid, RobertsonWebb.IsCut, Valuation.value_coe_eq_eval,
              cakeProfile, CutQuery.Answers] using valid
          have feasible : CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) :=
            (Replay.feasible_iff_exists_answer (cakeProfile profile) (i, a, amount)).mpr ⟨y, answer⟩
          have eq := (show policy.reply (detTranscript history, i, a, amount) = y ∧
            PolicyMatches policy history from agreesAt).1
          simp [detOracle, feasible, eq]; rfl
    have tailMatches : PolicyMatches policy history := by
      cases q with
      | eval => exact agreesAt
      | cut i a amount =>
        cases reply with
        | none => exact agreesAt
        | some y =>
          exact (show policy.reply (detTranscript history, i, a, amount) = y ∧
            PolicyMatches policy history from agreesAt).2
    obtain ⟨t, ht⟩ := ih tailLegal tailSuccessful tailMatches
    exact ⟨t + 1, by simp [RobertsonWebb.Protocol.run, ht, RobertsonWebb.Protocol.advance,
      issued, matched]⟩

theorem exists_det_replay (p : DetProtocol n) (profile : NormalizedProfile n)
    (h : DetHistory n) (follows : DetFollows p h)
    (legal : RobertsonWebb.Legal profile h) (successful : SuccessfulHistory h) :
    ∃ policy : CutPolicy n,
      policy.Legal (cakeProfile profile) ∧ DetRun p profile policy h := by
  obtain ⟨base, baseLegal⟩ := Replay.exists_legal_cutPolicy (cakeProfile profile)
  let events := (detEvents h).reverse
  let records := TranscriptExtension.observedCutRecords events
  let policy := TranscriptExtension.overridePolicy base records
  have consistent := TranscriptExtension.observedCutRecords_consistent events
  have valid := TranscriptExtension.observedCutRecords_valid (cakeProfile profile) events
    (detEvents_compatible profile h legal)
  have agrees : ∀ record ∈ records, policy.reply record.1 = record.2 := by
    rintro ⟨key, value⟩ mem
    exact TranscriptExtension.overridePolicy_agrees base records consistent mem
  exact ⟨policy, TranscriptExtension.overridePolicy_legal (cakeProfile profile) base baseLegal
    records valid, detRun_of_followed_matches p profile policy h follows legal successful
      (policyMatches_of_agrees policy h agrees)⟩

theorem detFollows_of_run {p : DetProtocol n} {profile : NormalizedProfile n}
    {policy : CutPolicy n} {h : DetHistory n} (run : DetRun p profile policy h) :
    DetFollows p h := by
  obtain ⟨time, hit⟩ := run
  induction time generalizing h with
  | zero =>
    cases hit
    exact DetFollows.nil
  | succ time ih =>
    cases prior : RobertsonWebb.Protocol.run p (detOracle profile policy) time with
    | inr D => simp [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance] at hit
    | inl history =>
      cases schedule : p history with
      | inr D =>
        simp [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance, schedule] at hit
      | inl q =>
        simp [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance, schedule] at hit
        subst h
        exact DetFollows.cons _ (ih prior) schedule

private theorem detHaltedAbsorbing (p : DetProtocol n) (oracle : RobertsonWebb.Oracle (Agent n))
    {t u : ℕ} {D : Division n}
    (halts : RobertsonWebb.Protocol.run p oracle t = .inr D) (hu : t ≤ u) :
    RobertsonWebb.Protocol.run p oracle u = .inr D := by
  induction u, hu using Nat.le_induction with
  | base => exact halts
  | succ _ _ ih => rw [RobertsonWebb.Protocol.run, ih, RobertsonWebb.Protocol.advance]

theorem detRun_length {p : DetProtocol n} {profile : NormalizedProfile n} {policy : CutPolicy n}
    {h : DetHistory n} {t : ℕ}
    (active : RobertsonWebb.Protocol.run p (detOracle profile policy) t = .inl h) :
    h.length = t := by
  induction t generalizing h with
  | zero =>
    cases active
    rfl
  | succ t ih =>
    cases prior : RobertsonWebb.Protocol.run p (detOracle profile policy) t with
    | inr output =>
      simp [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance] at active
    | inl history =>
      cases issued : p history with
      | inr output =>
        simp [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance, issued] at active
      | inl q =>
        have equal :
            (⟨q, detOracle profile policy history q⟩ : Sigma _) :: history = h := by
          simpa only [RobertsonWebb.Protocol.run, prior, RobertsonWebb.Protocol.advance, issued,
            Sum.inl.injEq] using active
        rw [← equal, List.length_cons, ih prior]

theorem DetReturns.le_length {p : DetProtocol n} {profile : NormalizedProfile n}
    {policy : CutPolicy n} {h earlier : DetHistory n} {D : Division n}
    (returns : DetReturns p profile policy h D) (live : DetRun p profile policy earlier) :
    earlier.length ≤ h.length := by
  obtain ⟨⟨t, active⟩, returned⟩ := returns
  obtain ⟨u, earlierActive⟩ := live
  rw [detRun_length active, detRun_length earlierActive]
  by_contra! tooLate
  have halts : RobertsonWebb.Protocol.run p (detOracle profile policy) (t + 1) = .inr D := by
    simp [RobertsonWebb.Protocol.run, active, RobertsonWebb.Protocol.advance, returned]
  rw [detHaltedAbsorbing p _ halts tooLate] at earlierActive
  cases earlierActive

theorem detReturns_unique {p : DetProtocol n} {profile : NormalizedProfile n}
    {policy : CutPolicy n} {h h' : DetHistory n} {D D' : Division n}
    (first : DetReturns p profile policy h D) (second : DetReturns p profile policy h' D') :
    h = h' ∧ D = D' := by
  obtain ⟨⟨t, active⟩, stop⟩ := first
  obtain ⟨⟨u, active'⟩, stop'⟩ := second
  rcases lt_trichotomy t u with earlier | simultaneous | later
  · have halts : RobertsonWebb.Protocol.run p (detOracle profile policy) (t + 1) = .inr D := by
      simp [RobertsonWebb.Protocol.run, active, RobertsonWebb.Protocol.advance, stop]
    rw [detHaltedAbsorbing p _ halts earlier] at active'
    cases active'
  · subst u
    rw [active] at active'
    cases active'
    rw [stop] at stop'
    cases stop'
    exact ⟨rfl, rfl⟩
  · have halts : RobertsonWebb.Protocol.run p (detOracle profile policy) (u + 1) = .inr D' := by
      simp [RobertsonWebb.Protocol.run, active', RobertsonWebb.Protocol.advance, stop']
    rw [detHaltedAbsorbing p _ halts later] at active
    cases active

theorem DetSolves.return_sound {p : DetProtocol n} {domain : NormalizedProfile n → Prop}
    {kind : Kind} {ε : ℝ} {accept : DetHistory n → Division n → Prop}
    (solves : DetSolves p domain kind ε accept) {profile : NormalizedProfile n}
    (admitted : domain profile) {policy : CutPolicy n}
    (legal : policy.Legal (cakeProfile profile)) {h : DetHistory n} {D : Division n}
    (returns : DetReturns p profile policy h D) :
    D.Complete ∧ ApproxProportional ε D kind profile ∧ accept h D := by
  obtain ⟨_, h', D', returned, accepted⟩ := solves profile admitted policy legal
  obtain ⟨rfl, rfl⟩ := detReturns_unique returns returned
  exact accepted

end Replay
end CutEvalTradeoff
