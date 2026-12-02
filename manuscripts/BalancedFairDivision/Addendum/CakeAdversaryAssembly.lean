import BalancedFairDivision.Addendum.CakeQueryModel

/-!
# Ledger adversaries for ordinary cake-query protocols

Ledgers are private to the adversary. Protocol decisions receive only the history of
ordinary queries and replies. A realizing profile supplies valid answers off the
scripted path as well, as required by `Oracle.Valid`.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeAdversaryAssembly

open CakeQueryModel

variable {Agent Output : Type*}

def Legal (profile : Profile Agent) (history : History Agent) : Prop :=
  ∀ entry ∈ history, entry.1.Valid profile entry.2

/-- A response commits to a ledger for the extended ordinary history. Any profile
realizing that ledger also realizes the old ledger and validates the new reply. -/
structure LedgerAdversary (protocol : Protocol Agent Output)
    (acceptable : Profile Agent → Output → Prop) where
  Ledger : History Agent → Type*
  initial : Ledger []
  realizes : {history : History Agent} → Ledger history → Profile Agent → Prop
  realizable : ∀ {history} (ledger : Ledger history), ∃ profile, realizes ledger profile
  respond : ∀ {history}, Ledger history → (query : Query Agent) →
    protocol history = .inl query → Σ reply : query.Reply, Ledger (⟨query, reply⟩ :: history)
  preserves : ∀ {history} (ledger : Ledger history) (query : Query Agent)
    (issued : protocol history = .inl query) (profile : Profile Agent),
    realizes (respond ledger query issued).2 profile →
      realizes ledger profile ∧ query.Valid profile (respond ledger query issued).1
  rejects : ∀ {history} (ledger : Ledger history) (output : Output),
    protocol history = .inr output → ∃ profile, realizes ledger profile ∧ ¬ acceptable profile output

namespace LedgerAdversary

variable {protocol : Protocol Agent Output} {acceptable : Profile Agent → Output → Prop}

noncomputable def ledgerAt (adversary : LedgerAdversary protocol acceptable) :
    (history : History Agent) → Option (adversary.Ledger history)
  | [] => some adversary.initial
  | ⟨query, reply⟩ :: history => by
    classical
    exact (adversary.ledgerAt history).bind fun ledger =>
      if issued : protocol history = .inl query then
        let response := adversary.respond ledger query issued
        if matched : response.1 = reply then some (matched ▸ response.2) else none
      else none

private theorem ledgerAt_cons (adversary : LedgerAdversary protocol acceptable)
    {history : History Agent} {ledger : adversary.Ledger history}
    (found : adversary.ledgerAt history = some ledger) (query : Query Agent)
    (issued : protocol history = .inl query) :
    adversary.ledgerAt (⟨query, (adversary.respond ledger query issued).1⟩ :: history) =
      some (adversary.respond ledger query issued).2 := by
  classical
  simp [ledgerAt, found, issued]

theorem legal_of_ledgerAt (adversary : LedgerAdversary protocol acceptable)
    (profile : Profile Agent) {history : History Agent} {ledger : adversary.Ledger history}
    (found : adversary.ledgerAt history = some ledger) (realized : adversary.realizes ledger profile) :
    Legal profile history := by
  classical
  induction history with
  | nil => simp [Legal]
  | cons entry history ih =>
    rcases entry with ⟨query, reply⟩
    cases previous : adversary.ledgerAt history with
    | none => simp [ledgerAt, previous] at found
    | some oldLedger =>
      by_cases issued : protocol history = .inl query
      · by_cases matched : (adversary.respond oldLedger query issued).1 = reply
        · subst reply
          rw [adversary.ledgerAt_cons previous query issued] at found
          cases found
          obtain ⟨oldRealized, validReply⟩ := adversary.preserves oldLedger query issued profile realized
          intro entry member
          rcases List.mem_cons.mp member with rfl | member
          · exact validReply
          · exact ih previous oldRealized entry member
        · simp [ledgerAt, previous, issued, matched] at found
      · simp [ledgerAt, previous, issued] at found

private def defaultReply (query : Query Agent) : query.Reply :=
  match query with
  | .eval .. => (0 : ℝ)
  | .cut .. => none

noncomputable def script (adversary : LedgerAdversary protocol acceptable) : Oracle Agent :=
  fun history query => by
    classical
    exact match adversary.ledgerAt history with
    | none => defaultReply query
    | some ledger =>
      if issued : protocol history = .inl query then (adversary.respond ledger query issued).1
      else defaultReply query

theorem ledgerAt_of_run (adversary : LedgerAdversary protocol acceptable)
    {steps : ℕ} {history : History Agent} (active : protocol.run adversary.script steps = .inl history) :
    ∃ ledger, adversary.ledgerAt history = some ledger := by
  induction steps generalizing history with
  | zero =>
    cases active
    exact ⟨adversary.initial, rfl⟩
  | succ steps ih =>
    cases previous : protocol.run adversary.script steps with
    | inr output => simp [Protocol.run, previous, Protocol.advance] at active
    | inl prior =>
      cases issued : protocol prior with
      | inr output => simp [Protocol.run, previous, Protocol.advance, issued] at active
      | inl query =>
        obtain ⟨ledger, found⟩ := ih previous
        have reply : adversary.script prior query = (adversary.respond ledger query issued).1 := by
          simp [script, found, issued]
        have extended : ⟨query, (adversary.respond ledger query issued).1⟩ :: prior = history := by
          simpa [Protocol.run, previous, Protocol.advance, issued, reply] using active
        rw [← extended]
        exact ⟨_, adversary.ledgerAt_cons found query issued⟩

theorem scripted_prefix_legal (adversary : LedgerAdversary protocol acceptable)
    {steps : ℕ} {history : History Agent} (active : protocol.run adversary.script steps = .inl history) :
    ∃ profile, Legal profile history := by
  obtain ⟨ledger, found⟩ := adversary.ledgerAt_of_run active
  obtain ⟨profile, realized⟩ := adversary.realizable ledger
  exact ⟨profile, adversary.legal_of_ledgerAt profile found realized⟩

/-- A single profile realizes the ledgers at every active stage of the script. -/
def RealizesRun (adversary : LedgerAdversary protocol acceptable) (profile : Profile Agent) : Prop :=
  ∀ steps history, protocol.run adversary.script steps = .inl history →
    ∃ ledger, adversary.ledgerAt history = some ledger ∧ adversary.realizes ledger profile

end LedgerAdversary

noncomputable def completeOracle (profile : Profile Agent) (script : Oracle Agent) : Oracle Agent :=
  fun history query => by
    classical
    exact if query.Valid profile (script history query) then script history query
      else Classical.choose (query.exists_valid profile)

theorem completeOracle_valid (profile : Profile Agent) (script : Oracle Agent) :
    (completeOracle profile script).Valid profile := by
  intro history query
  by_cases valid : query.Valid profile (script history query)
  · simp [completeOracle, valid]
  · simpa [completeOracle, valid] using Classical.choose_spec (query.exists_valid profile)

theorem replay_of_legal (protocol : Protocol Agent Output) (profile : Profile Agent)
    (script : Oracle Agent) {steps : ℕ} {history : History Agent}
    (active : protocol.run script steps = .inl history) (legal : Legal profile history) :
    protocol.run (completeOracle profile script) steps = .inl history := by
  induction steps generalizing history with
  | zero => exact active
  | succ steps ih =>
    cases previous : protocol.run script steps with
    | inr output => simp [Protocol.run, previous, Protocol.advance] at active
    | inl prior =>
      cases issued : protocol prior with
      | inr output => simp [Protocol.run, previous, Protocol.advance, issued] at active
      | inl query =>
        have extended : ⟨query, script prior query⟩ :: prior = history := by
          simpa [Protocol.run, previous, Protocol.advance, issued] using active
        subst history
        have valid := legal ⟨query, script prior query⟩ (List.mem_cons_self)
        have oldLegal : Legal profile prior := fun entry member => legal entry (List.mem_cons_of_mem _ member)
        simp [Protocol.run, ih previous oldLegal, Protocol.advance, issued, completeOracle, valid]

namespace LedgerAdversary

variable {protocol : Protocol Agent Output} {acceptable : Profile Agent → Output → Prop}

theorem invalid_output_of_stop (adversary : LedgerAdversary protocol acceptable)
    {steps : ℕ} {history : History Agent} {output : Output}
    (active : protocol.run adversary.script steps = .inl history)
    (stop : protocol history = .inr output) :
    ∃ profile oracle, oracle.Valid profile ∧
      protocol.HaltsAt oracle (steps + 1) output ∧ ¬ acceptable profile output := by
  obtain ⟨ledger, found⟩ := adversary.ledgerAt_of_run active
  obtain ⟨profile, realized, bad⟩ := adversary.rejects ledger output stop
  have replay := replay_of_legal protocol profile adversary.script active
    (adversary.legal_of_ledgerAt profile found realized)
  exact ⟨profile, _, completeOracle_valid profile adversary.script,
    by simp [Protocol.HaltsAt, Protocol.run, replay, Protocol.advance, stop], bad⟩

theorem nontermination_of_realizesRun (adversary : LedgerAdversary protocol acceptable)
    (live : ∀ steps, ∃ history, protocol.run adversary.script steps = .inl history)
    {profile : Profile Agent} (realized : adversary.RealizesRun profile) :
    ∃ oracle, oracle.Valid profile ∧ ∀ steps output, ¬ protocol.HaltsAt oracle steps output := by
  refine ⟨_, completeOracle_valid profile adversary.script, ?_⟩
  intro steps output halted
  obtain ⟨history, active⟩ := live steps
  obtain ⟨ledger, found, agrees⟩ := realized steps history active
  have replay := replay_of_legal protocol profile adversary.script active
    (adversary.legal_of_ledgerAt profile found agrees)
  simp [Protocol.HaltsAt, replay] at halted

theorem not_terminates_and_correct (adversary : LedgerAdversary protocol acceptable)
    (limit : (∀ steps, ∃ history, protocol.run adversary.script steps = .inl history) →
      ∃ profile, adversary.RealizesRun profile) :
    ¬ (protocol.Terminates ∧ ∀ profile oracle, oracle.Valid profile →
      ∀ steps output, protocol.HaltsAt oracle steps output → acceptable profile output) := by
  rintro ⟨terminates, correct⟩
  by_cases stops : ∃ steps history output,
      protocol.run adversary.script steps = .inl history ∧ protocol history = .inr output
  · obtain ⟨steps, history, output, active, stop⟩ := stops
    obtain ⟨profile, oracle, valid, halted, bad⟩ := adversary.invalid_output_of_stop active stop
    exact bad (correct profile oracle valid (steps + 1) output halted)
  · have live (steps : ℕ) : ∃ history, protocol.run adversary.script steps = .inl history := by
      induction steps with
      | zero => exact ⟨[], rfl⟩
      | succ steps ih =>
        obtain ⟨history, active⟩ := ih
        cases issued : protocol history with
        | inr output => exact (stops ⟨steps, history, output, active, issued⟩).elim
        | inl query => exact ⟨⟨query, adversary.script history query⟩ :: history,
          by simp [Protocol.run, active, Protocol.advance, issued]⟩
    obtain ⟨profile, realized⟩ := limit live
    obtain ⟨oracle, valid, neverHalts⟩ := adversary.nontermination_of_realizesRun live realized
    obtain ⟨steps, output, halted⟩ := terminates profile oracle valid
    exact neverHalts steps output halted

end LedgerAdversary


end FairDivision.BF.Addendum.CakeAdversaryAssembly
