import FairDivision.Cake.Valuation

/-! Deterministic Robertson–Webb queries and valid history-dependent oracles. -/

set_option autoImplicit false

namespace FairDivision.Cake.RobertsonWebb

open MeasureTheory Set

abbrev Profile (Agent : Type*) := Agent → Valuation

inductive Query (Agent : Type*) where
  | eval (agent : Agent) (left right : Point) (ordered : left ≤ right)
  | cut (agent : Agent) (left : Point) (amount : ℝ)

def Query.Reply {Agent : Type*} : Query Agent → Type
  | .eval .. => ℝ
  | .cut .. => Option Point

def IsCut {Agent : Type*} (profile : Profile Agent) (agent : Agent)
    (left : Point) (amount : ℝ) (right : Point) : Prop :=
  left ≤ right ∧ (profile agent).value left right = amount

def Query.Valid {Agent : Type*} (profile : Profile Agent) :
    (query : Query Agent) → query.Reply → Prop
  | .eval agent left right _, reply => reply = (profile agent).value left right
  | .cut agent left amount, some right => IsCut profile agent left amount right
  | .cut agent left amount, none => ¬ ∃ right, IsCut profile agent left amount right

theorem Query.cut_feasible_iff {Agent : Type*} (profile : Profile Agent) (agent : Agent)
    (left : Point) (amount : ℝ) :
    (∃ right, IsCut profile agent left amount right) ↔
      0 ≤ amount ∧ amount ≤ (profile agent).value left 1 := by
  have endpoint : (profile agent).value left 1 = (profile agent).toCakeMeasure.eval left 1 :=
    (profile agent).value_coe_eq_eval left 1
  simpa only [IsCut, Valuation.value_coe_eq_eval, endpoint, CutQuery.Answers, CutQuery.Feasible] using
    (Replay.feasible_iff_exists_answer (fun _ => (profile agent).toCakeMeasure)
      ((0 : Fin 1), left, amount)).symm

theorem Query.exists_valid {Agent : Type*} (profile : Profile Agent) (query : Query Agent) :
    ∃ reply, query.Valid profile reply := by
  cases query with
  | eval => exact ⟨_, rfl⟩
  | cut agent left amount =>
    by_cases existsCut : ∃ right, IsCut profile agent left amount right
    · obtain ⟨right, valid⟩ := existsCut
      exact ⟨some right, valid⟩
    · exact ⟨none, existsCut⟩

/-- A transcript, stored most recent query first. -/
abbrev History (Agent : Type*) := List (Sigma (Query.Reply (Agent := Agent)))

abbrev Protocol (Agent Output : Type*) := History Agent → Sum (Query Agent) Output

/-- The reply may depend on the entire history, not just the current query. -/
abbrev Oracle (Agent : Type*) := History Agent → (query : Query Agent) → query.Reply

def Oracle.Valid {Agent : Type*} (oracle : Oracle Agent) (profile : Profile Agent) : Prop :=
  ∀ history (query : Query Agent), query.Valid profile (oracle history query)

theorem exists_valid_oracle {Agent : Type*} (profile : Profile Agent) :
    ∃ oracle : Oracle Agent, oracle.Valid profile := by
  refine ⟨fun _ query => Classical.choose (query.exists_valid profile), ?_⟩
  intro _ query
  exact Classical.choose_spec (query.exists_valid profile)

def Protocol.advance {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) : Sum (History Agent) Output → Sum (History Agent) Output
  | .inr output => .inr output
  | .inl history =>
    match protocol history with
    | .inr output => .inr output
    | .inl query => .inl (⟨query, oracle history query⟩ :: history)

/-- A run is determined by the protocol and the oracle. A halted state is absorbing. -/
def Protocol.run {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) : ℕ → Sum (History Agent) Output
  | 0 => .inl []
  | steps + 1 => protocol.advance oracle (protocol.run oracle steps)

def Protocol.HaltsAt {Agent Output : Type*} (protocol : Protocol Agent Output)
    (oracle : Oracle Agent) (steps : ℕ) (output : Output) : Prop :=
  protocol.run oracle steps = .inr output

/-- The finite halting time may depend on both the profile and the valid replies. -/
def Protocol.Terminates {Agent Output : Type*} (protocol : Protocol Agent Output) : Prop :=
  ∀ (profile : Profile Agent) (oracle : Oracle Agent), oracle.Valid profile →
    ∃ steps output, protocol.HaltsAt oracle steps output

end FairDivision.Cake.RobertsonWebb
