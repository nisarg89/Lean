import BalancedFairDivision.Addendum.CakeLowerCutResponse

/-!
Dispatch both ordinary Fin 16 query forms using the same recorded-knot ledger.
The starting state and the halt-rejection argument are parameters: this is the
response interface, not the query lower-bound headline.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerResponseAssembly

open CakeQueryModel CakeAdversaryAssembly CakeRigidMeasureLedger
open CakeLowerReplyBridge CakeLowerEvalPolicy CakeLowerCutResponse

variable {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}

structure State (fixed : FixedCopies) (lower upper : ℝ) (history : History (Fin 16)) where
  ledger : Ledger fixed lower upper history
  hidden : HiddenState ledger

def State.realizes (state : State fixed lower upper history) (profile : Profile (Fin 16)) : Prop :=
  state.ledger.realizes profile

/-- Realization uses the committed recorded values and the original rigid-to-Fin 16
profile reindexing, without requiring the realizing profile to preserve hidden cuts. -/
theorem State.realizes_iff (state : State fixed lower upper history) (profile : Profile (Fin 16)) :
    state.realizes profile ↔ ∃ stage : Stage, stage.agrees state.ledger.recorded ∧
      profile = profile16 (stage.profile fixed) := Iff.rfl

structure Response (state : State fixed lower upper history) (query : Query (Fin 16)) where
  reply : query.Reply
  next : State fixed lower upper (⟨query, reply⟩ :: history)
  support_mono : state.hidden.support ⊆ next.hidden.support
  recorded_mono : ∀ row point value, state.ledger.recorded row point value →
    next.ledger.recorded row point value
  preserves : ∀ profile, next.realizes profile → state.realizes profile ∧ query.Valid profile reply

private theorem response_exists (state : State fixed lower upper history) (hlo : 0 < lower)
    (hhi : lower < upper) (query : Query (Fin 16)) : Nonempty (Response state query) := by
  cases query with
  | eval agent left right ordered =>
    obtain ⟨result, support⟩ :=
      exists_eval_response_mono state.ledger state.hidden hlo hhi agent left right ordered
    refine ⟨⟨result.reply, ⟨result.next, result.hiddenState⟩, support, ?_, ?_⟩⟩
    · intro row point value h
      change result.next.recorded row point value
      rw [result.recorded_eq]
      exact Or.inl h
    · exact fun _ h => result.preserves h
  | cut agent left amount =>
    obtain ⟨reply, next, hidden, hs, hr, hp⟩ :=
      exists_cut_response_mono state.ledger state.hidden hlo hhi agent left amount
    exact ⟨⟨reply, ⟨next, hidden⟩, hs, hr, hp⟩⟩

noncomputable def response (state : State fixed lower upper history) (hlo : 0 < lower)
    (hhi : lower < upper) (query : Query (Fin 16)) : Response state query :=
  Classical.choice (response_exists state hlo hhi query)

variable {Output : Type*}

/-- Build the ordinary adversary with a concrete response policy; its initial
state and an actual rejection theorem for its halt states remain explicit. -/
noncomputable def ledgerAdversary (hlo : 0 < lower) (hhi : lower < upper)
    (protocol : Protocol (Fin 16) Output) (acceptable : Profile (Fin 16) → Output → Prop)
    (start : State fixed lower upper [])
    (rejects : ∀ {h} (state : State fixed lower upper h) (output : Output),
      protocol h = .inr output → ∃ profile, state.realizes profile ∧ ¬ acceptable profile output) :
    LedgerAdversary protocol acceptable where
  Ledger := State fixed lower upper
  initial := start
  realizes := State.realizes
  realizable := fun state => ⟨_, state.ledger.stage, state.ledger.agrees, rfl⟩
  respond := fun state query _ =>
    let result := response state hlo hhi query
    ⟨result.reply, result.next⟩
  preserves := fun state query _ => (response state hlo hhi query).preserves
  rejects := rejects

theorem ledgerAdversary_respond_mono (hlo : 0 < lower) (hhi : lower < upper)
    {protocol : Protocol (Fin 16) Output} {acceptable : Profile (Fin 16) → Output → Prop}
    (start : State fixed lower upper [])
    (rejects : ∀ {h} (state : State fixed lower upper h) (output : Output),
      protocol h = .inr output → ∃ profile, state.realizes profile ∧ ¬ acceptable profile output)
    (state : State fixed lower upper history) (query : Query (Fin 16))
    (issued : protocol history = .inl query) :
    let next := ((ledgerAdversary hlo hhi protocol acceptable start rejects).respond
      state query issued).2
    state.hidden.support ⊆ next.hidden.support ∧
      ∀ row point value,
        state.ledger.recorded row point value → next.ledger.recorded row point value :=
  ⟨(response state hlo hhi query).support_mono, (response state hlo hhi query).recorded_mono⟩

/-- Consecutive states retrieved along the actual scripted history have nested
supports and agree on the entire earlier knot relation. -/
theorem ledgerAt_cons_mono (hlo : 0 < lower) (hhi : lower < upper)
    {protocol : Protocol (Fin 16) Output} {acceptable : Profile (Fin 16) → Output → Prop}
    (start : State fixed lower upper [])
    (rejects : ∀ {h} (state : State fixed lower upper h) (output : Output),
      protocol h = .inr output → ∃ profile, state.realizes profile ∧ ¬ acceptable profile output)
    {state : State fixed lower upper history} {query : Query (Fin 16)} {reply : query.Reply}
    {next : State fixed lower upper (⟨query, reply⟩ :: history)}
    (found : (ledgerAdversary hlo hhi protocol acceptable start rejects).ledgerAt history =
      some state)
    (foundNext : (ledgerAdversary hlo hhi protocol acceptable start rejects).ledgerAt
      (⟨query, reply⟩ :: history) = some next) :
    state.hidden.support ⊆ next.hidden.support ∧
      ∀ row point value,
        state.ledger.recorded row point value → next.ledger.recorded row point value := by
  classical
  let adv := ledgerAdversary hlo hhi protocol acceptable start rejects
  change adv.ledgerAt history = some state at found
  change adv.ledgerAt (⟨query, reply⟩ :: history) = some next at foundNext
  by_cases issued : protocol history = .inl query
  · by_cases matched : (adv.respond state query issued).1 = reply
    · subst reply
      have expected : adv.ledgerAt (⟨query, (adv.respond state query issued).1⟩ :: history) =
          some (adv.respond state query issued).2 := by
        simp [LedgerAdversary.ledgerAt, found, Option.bind, issued]
      rw [expected] at foundNext
      cases foundNext
      exact ledgerAdversary_respond_mono hlo hhi start rejects state query issued
    · simp [LedgerAdversary.ledgerAt, found, Option.bind, issued, matched] at foundNext
  · simp [LedgerAdversary.ledgerAt, found, Option.bind, issued] at foundNext


end FairDivision.BF.Addendum.CakeLowerResponseAssembly
