import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Robertson-Webb queries on the unit interval. Physical length is independent of
the valuation measures. Decisions see only previous queries and their replies.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryModel

open MeasureTheory Set

abbrev Point := Set.Icc (0 : ℝ) 1

def length (left right : ℝ) : ℝ := right - left

/-- A Borel probability measure concentrated on the cake, with no point masses. -/
structure Valuation where
  measure : Measure ℝ
  probability : IsProbabilityMeasure measure
  atomless : NullSingletonClass measure
  full : measure (Icc 0 1) = 1

attribute [instance] Valuation.probability Valuation.atomless

abbrev Profile (Agent : Type*) := Agent → Valuation

namespace Valuation

noncomputable def value (valuation : Valuation) (left right : ℝ) : ℝ :=
  valuation.measure.real (Icc left right)

theorem value_nonneg (valuation : Valuation) (left right : ℝ) :
    0 ≤ valuation.value left right := ENNReal.toReal_nonneg

@[simp] theorem value_self (valuation : Valuation) (point : ℝ) :
    valuation.value point point = 0 := by
  simp [value, Measure.real, measure_singleton]

@[simp] theorem value_cake (valuation : Valuation) : valuation.value 0 1 = 1 := by
  simp [value, Measure.real, valuation.full]

theorem value_mono (valuation : Valuation) {left right innerLeft innerRight : ℝ}
    (hle : left ≤ innerLeft) (hre : innerRight ≤ right) :
    valuation.value innerLeft innerRight ≤ valuation.value left right :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Icc_subset_Icc hle hre))

private theorem integral_one (valuation : Valuation) {left right : ℝ} :
    (∫ _ in Icc left right, (1 : ℝ) ∂valuation.measure) = valuation.value left right := by
  simp [integral_const, measureReal_restrict_apply, value]

theorem value_add (valuation : Valuation) {left mid right : ℝ}
    (hlm : left ≤ mid) (hmr : mid ≤ right) :
    valuation.value left mid + valuation.value mid right = valuation.value left right := by
  have intervalMass {start finish : ℝ} (ordered : start ≤ finish) :
      (∫ _ in start..finish, (1 : ℝ) ∂valuation.measure) = valuation.value start finish := by
    rw [intervalIntegral.integral_of_le ordered, ← integral_Icc_eq_integral_Ioc, integral_one]
  simpa only [intervalMass hlm, intervalMass hmr, intervalMass (hlm.trans hmr)] using
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const (μ := valuation.measure) (c := (1 : ℝ)) (a := left) (b := mid))
      (intervalIntegrable_const (μ := valuation.measure) (c := (1 : ℝ)) (a := mid) (b := right)))

theorem continuousOn_cumulative (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (valuation.value left) (Icc left right) := by
  simpa only [integral_one] using
    (intervalIntegral.continuousOn_primitive_Icc
      (a := left) (b := right) (μ := valuation.measure)
      (integrable_const (1 : ℝ)).integrableOn)

theorem continuousOn_reverse (valuation : Valuation) (left right : ℝ) :
    ContinuousOn (fun point => valuation.value point right) (Icc left right) := by
  have constant : ContinuousOn (fun _ : ℝ => valuation.value left right) (Icc left right) :=
    continuousOn_const
  refine (constant.sub (valuation.continuousOn_cumulative left right)).congr ?_
  intro point mem
  change valuation.value point right = valuation.value left right - valuation.value left point
  have hadd := valuation.value_add mem.1 mem.2
  linarith

theorem cut_exists (valuation : Valuation) {left right amount : ℝ} (ordered : left ≤ right)
    (nonneg : 0 ≤ amount) (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value left point = amount := by
  apply intermediate_value_Icc ordered (valuation.continuousOn_cumulative left right)
  exact ⟨by simpa using nonneg, available⟩

theorem reverse_cut_exists (valuation : Valuation) {left right amount : ℝ}
    (ordered : left ≤ right) (nonneg : 0 ≤ amount)
    (available : amount ≤ valuation.value left right) :
    ∃ point ∈ Icc left right, valuation.value point right = amount := by
  apply intermediate_value_Icc' ordered (valuation.continuousOn_reverse left right)
  exact ⟨by simpa using nonneg, available⟩

end Valuation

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
  constructor
  · rintro ⟨right, _, hvalue⟩
    rw [← hvalue]
    exact ⟨(profile agent).value_nonneg _ _, (profile agent).value_mono le_rfl right.property.2⟩
  · rintro ⟨hnonneg, havailable⟩
    obtain ⟨right, mem, hvalue⟩ := (profile agent).cut_exists left.property.2 hnonneg havailable
    exact ⟨⟨right, left.property.1.trans mem.1, mem.2⟩, mem.1, hvalue⟩

theorem Query.exists_valid {Agent : Type*} (profile : Profile Agent) (query : Query Agent) :
    ∃ reply, query.Valid profile reply := by
  cases query with
  | eval => exact ⟨_, rfl⟩
  | cut agent left amount =>
    by_cases existsCut : ∃ right, IsCut profile agent left amount right
    · obtain ⟨right, valid⟩ := existsCut
      exact ⟨some right, valid⟩
    · exact ⟨none, existsCut⟩

/-- A connected four-agent finish: five ordered endpoints cut four intervals,
and the permutation assigns one interval to each agent. -/
structure FourPieceOutput where
  cuts : Fin 5 → Point
  assignment : Equiv.Perm (Fin 4)
  monotone_cuts : Monotone cuts
  starts_at_zero : (cuts 0 : ℝ) = 0
  ends_at_one : (cuts 4 : ℝ) = 1

namespace FourPieceOutput

def pieceSet (output : FourPieceOutput) (piece : Fin 4) : Set ℝ :=
  Icc (output.cuts piece.castSucc : ℝ) (output.cuts piece.succ : ℝ)

/-- The value matrix induced by a profile and a concrete finished partition. -/
noncomputable def pieceValue (profile : Profile (Fin 4))
    (output : FourPieceOutput) (agent piece : Fin 4) : ℝ :=
  (profile agent).value (output.cuts piece.castSucc) (output.cuts piece.succ)

/-- Exact envy-freeness for the intervals assigned by `output.assignment`. -/
def EnvyFree (profile : Profile (Fin 4)) (output : FourPieceOutput) : Prop :=
  ∀ agent piece,
    pieceValue profile output agent piece ≤
      pieceValue profile output agent (output.assignment agent)

end FourPieceOutput

/-- A transcript, stored most recent query first. -/
abbrev History (Agent : Type*) := List (Sigma (Query.Reply (Agent := Agent)))

abbrev Protocol (Agent Output : Type*) := History Agent → Sum (Query Agent) Output

abbrev FourPieceProtocol := Protocol (Fin 4) FourPieceOutput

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

end FairDivision.BF.Addendum.CakeQueryModel
