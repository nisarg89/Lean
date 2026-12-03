import FairDivision.Cake.RobertsonWebb
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Frozen comparison for Proportional Cake and Burnt Cake Cutting With Linear
Cuts and Near-Linear Evaluations, manuscript revision 63fcde9.

This module defines the reviewed interpreting declarations independently and
admits the five reviewed theorem signatures. The verifier imports the proof
certificate in a separate Lean environment and audits its transitive axioms.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open MeasureTheory
open scoped BigOperators ENNReal

def Event.cutCount {n : ℕ} : Event n → ℕ
  | .inr (.inl _) => 1
  | _ => 0

def Event.evalCount {n : ℕ} : Event n → ℕ
  | .inl _ => 1
  | _ => 0

def History.cutCount {n : ℕ} (h : History n) : ℕ :=
  ∑ j : Fin h.1, (h.2 j).cutCount

def History.evalCount {n : ℕ} (h : History n) : ℕ :=
  ∑ j : Fin h.1, (h.2 j).evalCount

def RunState.eventHistory {n : ℕ} : RunState n → History n
  | .running h _ _ => h
  | .returned h _ _ => h

def RunState.cutCount {n : ℕ} (state : RunState n) : ℕ :=
  state.eventHistory.cutCount

def RunState.evalCount {n : ℕ} (state : RunState n) : ℕ :=
  state.eventHistory.evalCount

def Protocol.cutCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : ℝ≥0∞ :=
  ⨆ t : ℕ, ((p.run profile policy seed t).cutCount : ℝ≥0∞)

def Protocol.evalCost {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : ℝ≥0∞ :=
  ⨆ t : ℕ, ((p.run profile policy seed t).evalCount : ℝ≥0∞)

def Protocol.expectedEvals {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : ℝ≥0∞ :=
  ∫⁻ seed, p.evalCost profile policy seed ∂seedLaw

end FairDivision.Cake

namespace FairDivision.Cake.RobertsonWebb

def Query.isCut {Agent : Type*} : Query Agent → Bool
  | .eval .. => false
  | .cut .. => true

def History.cutCount {Agent : Type*} (h : History Agent) : ℕ :=
  h.countP fun event => event.1.isCut

def History.evalCount {Agent : Type*} (h : History Agent) : ℕ :=
  h.countP fun event => !event.1.isCut

def History.HasCut {Agent : Type*} (h : History Agent) (x : Point) : Prop :=
  ∃ i a amount, (⟨.cut i a amount, some x⟩ : Sigma (Query.Reply (Agent := Agent))) ∈ h

end FairDivision.Cake.RobertsonWebb

namespace CutEvalTradeoff

open FairDivision.Cake MeasureTheory Set
open scoped ENNReal

abbrev NormalizedProfile (n : ℕ) := RobertsonWebb.Profile (Fin n)

def cakeProfile {n : ℕ} (profile : NormalizedProfile n) : Profile n :=
  fun i => (profile i).toCakeMeasure

def KSimilar {n : ℕ} (K : ℝ) (good : Finset (Agent n))
    (profile : NormalizedProfile n) : Prop :=
  ∀ i ∈ good, ∀ j ∈ good, ∀ s : Set Point, MeasurableSet s →
    (cakeProfile profile i).measure.real s ≤ K * (cakeProfile profile j).measure.real s

def Hungry {n : ℕ} (profile : NormalizedProfile n) : Prop :=
  ∀ i (left right : Point), left < right → 0 < (cakeProfile profile i).eval left right

/-- At ε = 0 this is exact proportionality. Complete output is imposed by each
protocol guarantee, for both the cake and burnt cake. -/
def ApproxProportional {n : ℕ} (ε : ℝ) (D : Division n) (kind : Kind)
    (profile : NormalizedProfile n) : Prop :=
  ∀ i : Agent n, let share := (cakeProfile profile i).measure.real (D.piece i)
    match kind with
    | .cake => (1 - ε) / (n : ℝ) ≤ share
    | .burntCake => share ≤ (1 + ε) / (n : ℝ)

abbrev DetProtocol (n : ℕ) := RobertsonWebb.Protocol (Agent n) (Division n)

abbrev DetHistory (n : ℕ) := RobertsonWebb.History (Agent n)

/-- Queries and their replies, in most-recent-first order. A failed cut cannot
occur in a legal run and contributes no event to the shared policy transcript. -/
def detEvent {n : ℕ} (event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n))) :
    Option (QueryEvent n) :=
  match event with
  | ⟨.eval i a b _, value⟩ => some (.inl ((i, a, b), value))
  | ⟨.cut i a amount, some b⟩ => some (.inr ((i, a, amount), b))
  | ⟨.cut _ _ _, none⟩ => none

def detEvents {n : ℕ} (h : DetHistory n) : List (QueryEvent n) :=
  h.filterMap detEvent

def detTranscript {n : ℕ} : DetHistory n → QueryHistory n
  | [] => QueryHistory.empty
  | e :: h => match detEvent e with
    | none => detTranscript h
    | some event => (detTranscript h).push event

def detOracle {n : ℕ} (profile : NormalizedProfile n) (policy : CutPolicy n) :
    RobertsonWebb.Oracle (Agent n) := by
  classical
  exact fun h q => match q with
  | .eval i a b _ => (profile i).value a b
  | .cut i a amount =>
    if CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) then
      some (policy.reply (detTranscript h, i, a, amount))
    else none

def DetRun {n : ℕ} (p : DetProtocol n) (profile : NormalizedProfile n)
    (policy : CutPolicy n) (h : DetHistory n) : Prop :=
  ∃ t, RobertsonWebb.Protocol.run p (detOracle profile policy) t = .inl h

def DetReturns {n : ℕ} (p : DetProtocol n) (profile : NormalizedProfile n)
    (policy : CutPolicy n) (h : DetHistory n) (D : Division n) : Prop :=
  DetRun p profile policy h ∧ p h = .inr D

/-- Correctness and termination for every legal reply rule on admitted profiles.
The controller must also issue only feasible requests on reachable histories. -/
def DetSolves {n : ℕ} (p : DetProtocol n) (domain : NormalizedProfile n → Prop)
    (kind : Kind) (ε : ℝ) (accept : DetHistory n → Division n → Prop) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    (∀ h, DetRun p profile policy h →
      ∀ i a amount, p h = .inl (.cut i a amount) →
        CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile)) ∧
    ∃ h D, DetReturns p profile policy h D ∧
      D.Complete ∧ ApproxProportional ε D kind profile ∧ accept h D

def DetPrefix {n : ℕ} (p : DetProtocol n) (domain : NormalizedProfile n → Prop) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    ∀ h, DetRun p profile policy h →
      match p h with
      | .inl (.eval _ a b _) => a = 0 ∧ (b = 0 ∨ b = 1 ∨ RobertsonWebb.History.HasCut h b)
      | .inl (.cut _ a _) => a = 0
      | .inr _ => True

def RandSolves {n : ℕ} (p : Protocol n) (domain : NormalizedProfile n → Prop)
    (kind : Kind) (ε : ℝ) (accept : History n → Division n → Prop) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    p.Legal (cakeProfile profile) policy ∧
    ∀ seed, ∃ t h D q, p.run (cakeProfile profile) policy seed t = .returned h D q ∧
      D.Complete ∧ ApproxProportional ε D kind profile ∧ accept h D

def RandPrefix {n : ℕ} (p : Protocol n) (domain : NormalizedProfile n → Prop) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    ∀ seed t h transcript draws,
      p.run (cakeProfile profile) policy seed t = .running h transcript draws →
      match p.next h with
      | .inl (.inl (_, a, b)) => a = 0 ∧ (b = 0 ∨ b = 1 ∨ h.HasCut b)
      | .inl (.inr (_, a, _)) => a = 0
      | .inr _ => True

/-- Every endpoint in the finite interval representation is an endpoint of the
cake or was returned by a cut. -/
def EndpointsFromCuts {n : ℕ} (hasCut : Point → Prop) (D : Division n) : Prop :=
  ∀ j : Fin D.1,
    (let x := (D.2 j).2.1; x = 0 ∨ x = 1 ∨ hasCut x) ∧
    (let x := (D.2 j).2.2.1; x = 0 ∨ x = 1 ∨ hasCut x)

def DetBudget {n : ℕ} (p : DetProtocol n) (domain : NormalizedProfile n → Prop)
    (cuts evals : ℝ) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    ∀ h, DetRun p profile policy h →
      (RobertsonWebb.History.cutCount h : ℝ) ≤ cuts ∧ (RobertsonWebb.History.evalCount h : ℝ) ≤ evals

def DetUpper {n : ℕ} (domain : NormalizedProfile n → Prop)
    (kind : Kind) (ε : ℝ) (connected : Bool) (cuts evals : ℝ) : Prop :=
  ∃ p : DetProtocol n, DetPrefix p domain ∧
    DetSolves p domain kind ε (fun h D =>
      (connected = true → D.Connected) ∧ EndpointsFromCuts (RobertsonWebb.History.HasCut h) D) ∧
    DetBudget p domain cuts evals

def nLogN (n : ℕ) : ℝ := n * Real.log n

/-- Max with 1 keeps the asymptotic expression positive at small n. -/
def nLogNLogLogN (n : ℕ) : ℝ := nLogN n * max 1 (Real.log (Real.log n))

def ExactTradeoff : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ kind : Kind,
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ n : ℕ, 2 ≤ n →
        DetUpper (n := n) (fun _ => True) kind 0 true (C * n) (E * (n : ℝ) ^ (1 + δ))

def ApproximateUpper (kind : Kind) (ε : ℝ) : Prop :=
  ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ n : ℕ, 2 ≤ n →
      DetUpper (n := n) (fun _ => True) kind ε true (C * n) (E * nLogN n)

/-- An o(n log n) cut budget is uniform over admitted profiles and valid
reply rules. The hard evaluation instance and rule may depend on n. -/
def ApproximateLower (kind : Kind) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ family : ∀ n : ℕ, DetProtocol n,
    (∀ n : ℕ, 2 ≤ n → DetSolves (family n) (fun _ => True) kind ε (fun _ _ => True)) →
    (∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ profile policy, policy.Legal (cakeProfile profile) →
        ∀ h, DetRun (family n) profile policy h → (RobertsonWebb.History.cutCount h : ℝ) ≤ a * nLogN n) →
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ profile policy h D, policy.Legal (cakeProfile profile) ∧
        DetReturns (family n) profile policy h D ∧ c * nLogN n ≤ (RobertsonWebb.History.evalCount h : ℝ)

def ApproximateTradeoff : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ kind : Kind,
    ApproximateUpper kind ε ∧ ApproximateLower kind ε

def SimilarTradeoff : Prop :=
  ∀ kind : Kind, ∃ family : (n : ℕ) → ℝ → Finset (Agent n) → DetProtocol n,
    (∀ n : ℕ, 2 ≤ n → ∀ K : ℝ, 1 ≤ K → ∀ good : Finset (Agent n),
      let p := family n K good
      DetPrefix p (KSimilar K good) ∧
      DetSolves p (KSimilar K good) kind 0
        (fun h D => EndpointsFromCuts (RobertsonWebb.History.HasCut h) D)) ∧
    (∀ K B : ℝ, 1 ≤ K → 0 ≤ B →
      ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
        ∀ n : ℕ, 2 ≤ n → ∀ good : Finset (Agent n),
          ((n - good.card : ℕ) : ℝ) ≤ B * n / Real.log n →
          DetBudget (family n K good) (KSimilar K good) (C * n) (E * nLogNLogLogN n)) ∧
    (∀ c : ℝ, 0 < c →
      ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
        ∀ n : ℕ, 2 ≤ n → ∀ K : ℝ, 1 ≤ K → K ≤ 1 + Real.log n ^ (-c) →
          DetBudget (family n K Finset.univ) (KSimilar K Finset.univ) (C * n) (E * nLogN n))

def NearUniformLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ ε : ℝ, 0 < ε →
    ∀ kind : Kind, ∀ n : ℕ, N ≤ n → ∀ p : DetProtocol n,
      DetSolves p (KSimilar (1 + ε) Finset.univ) kind 0 (fun _ _ => True) →
      ∃ profile policy h D, KSimilar (1 + ε) Finset.univ profile ∧
        policy.Legal (cakeProfile profile) ∧ DetReturns p profile policy h D ∧
        c * nLogN n ≤ (h.length : ℝ)

def RandomizedBudget : Prop :=
  ∀ kind : Kind, ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ n : ℕ, 2 ≤ n → ∃ p : Protocol n,
      RandPrefix p Hungry ∧
      RandSolves p Hungry kind 0 (fun h D => D.Connected ∧ EndpointsFromCuts h.HasCut D) ∧
      ∀ profile, Hungry profile → ∀ policy, policy.Legal (cakeProfile profile) →
        (∀ seed, p.cutCost (cakeProfile profile) policy seed ≤ ENNReal.ofReal (C * n)) ∧
        p.expectedEvals (cakeProfile profile) policy ≤ ENNReal.ofReal (E * nLogN n)


theorem exact_tradeoff : ExactTradeoff := by
  sorry

theorem approximate_tradeoff : ApproximateTradeoff := by
  sorry

theorem similar_tradeoff : SimilarTradeoff := by
  sorry

theorem near_uniform_lower : NearUniformLower := by
  sorry

theorem randomized_budget : RandomizedBudget := by
  sorry

end CutEvalTradeoff
