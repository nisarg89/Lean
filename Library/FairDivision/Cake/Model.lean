import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Robertson–Webb model for randomized proportional cake cutting

The model uses history-only replay and Mathlib’s countable product measure
for independent uniform draws.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open MeasureTheory Set
open scoped ENNReal

abbrev Point := Set.Icc (0 : ℝ) 1
abbrev Agent (n : ℕ) := Fin n
abbrev Seed := ℕ → Point

/-- Every tape is admissible for pathwise correctness, including null tapes. -/
def seedLaw : Measure Seed := Measure.infinitePi (fun _ : ℕ => (volume : Measure Point))

theorem seedLaw_finiteMarginal (I : Finset ℕ) :
    seedLaw.map I.restrict = Measure.pi (fun _ : I => (volume : Measure Point)) :=
  Measure.infinitePi_map_restrict _

structure CakeMeasure where
  measure : Measure Point
  finite : IsFiniteMeasure measure
  atomless : NullSingletonClass measure

attribute [instance] CakeMeasure.finite CakeMeasure.atomless

abbrev Profile (n : ℕ) := Agent n → CakeMeasure

def CakeMeasure.total (μ : CakeMeasure) : ℝ := μ.measure.real univ

def CakeMeasure.eval (μ : CakeMeasure) (left right : Point) : ℝ :=
  μ.measure.real (Icc left right)

/-- Left endpoint, right endpoint, and their respective inclusion flags.
When endpoints coincide, both flags must be true for the singleton to be included. -/
abbrev Interval := Point × Point × Bool × Bool

def Interval.points (I : Interval) : Set Point :=
  {x | (if I.2.2.1 then I.1 ≤ x else I.1 < x) ∧
       (if I.2.2.2 then x ≤ I.2.1 else x < I.2.1)}

/-- A finite list of labelled intervals, encoded by size and indexed entries. -/
abbrev Division (n : ℕ) := Σ m : ℕ, Fin m → Agent n × Interval

def Division.piece {n : ℕ} (D : Division n) (i : Agent n) : Set Point :=
  ⋃ j : Fin D.1, if (D.2 j).1 = i then (D.2 j).2.points else ∅

/-- Each cake point belongs to exactly one labelled interval, not just almost everywhere. -/
def Division.Complete {n : ℕ} (D : Division n) : Prop :=
  ∀ x : Point, ∃! j : Fin D.1, x ∈ (D.2 j).2.points

/-- A piece can be empty or an interval, even if represented by several adjacent entries. -/
def Division.Connected {n : ℕ} (D : Division n) : Prop :=
  ∀ i, D.piece i = ∅ ∨ ∃ I : Interval, D.piece i = I.points

inductive Kind where
  | cake
  | burntCake

def Division.Proportional {n : ℕ} (D : Division n) (kind : Kind) (profile : Profile n) : Prop :=
  ∀ i, let share := (profile i).measure.real (D.piece i)
       let threshold := (profile i).total / (n : ℝ)
       match kind with
       | .cake => threshold ≤ share
       | .burntCake => share ≤ threshold

abbrev EvalQuery (n : ℕ) := Agent n × Point × Point
abbrev CutQuery (n : ℕ) := Agent n × Point × ℝ
abbrev Query (n : ℕ) := EvalQuery n ⊕ CutQuery n

def CutQuery.Feasible {n : ℕ} (q : CutQuery n) (profile : Profile n) : Prop :=
  0 ≤ q.2.2 ∧ q.2.2 ≤ (profile q.1).eval q.2.1 1

def CutQuery.Answers {n : ℕ} (q : CutQuery n) (profile : Profile n) (y : Point) : Prop :=
  q.2.1 ≤ y ∧ (profile q.1).eval q.2.1 y = q.2.2

/-- Each event has a reply of the corresponding type, or records a uniform draw. -/
abbrev Event (n : ℕ) := (EvalQuery n × ℝ) ⊕ ((CutQuery n × Point) ⊕ Point)
abbrev History (n : ℕ) := Σ m : ℕ, Fin m → Event n

abbrev QueryEvent (n : ℕ) := (EvalQuery n × ℝ) ⊕ (CutQuery n × Point)
abbrev QueryHistory (n : ℕ) := Σ m : ℕ, Fin m → QueryEvent n

def QueryHistory.empty {n : ℕ} : QueryHistory n := ⟨0, Fin.elim0⟩

def QueryHistory.push {n : ℕ} (h : QueryHistory n) (e : QueryEvent n) : QueryHistory n :=
  ⟨h.1 + 1, Fin.cons e h.2⟩

def History.empty {n : ℕ} : History n := ⟨0, Fin.elim0⟩

def History.push {n : ℕ} (h : History n) (e : Event n) : History n :=
  ⟨h.1 + 1, Fin.cons e h.2⟩

/-- The only actions are an RW query, a request for a fresh draw, and return. -/
abbrev Step (n : ℕ) := Query n ⊕ (Unit ⊕ Division n)

structure Protocol (n : ℕ) where
  next : History n → Step n
  measurable_next : Measurable next

/-- The oracle can use the entire RW transcript and current cut request.
Private draws are not transcript events; evaluation answers need no policy. -/
structure CutPolicy (n : ℕ) where
  reply : QueryHistory n × CutQuery n → Point
  measurable_reply : Measurable reply

def CutPolicy.Legal {n : ℕ} (policy : CutPolicy n) (profile : Profile n) : Prop :=
  ∀ (h : QueryHistory n) (q : CutQuery n),
    q.Feasible profile → q.Answers profile (policy.reply (h, q))

inductive RunState (n : ℕ) where
  | running (history : History n) (transcript : QueryHistory n) (draws : ℕ)
  | returned (history : History n) (division : Division n) (queries : ℕ)

def RunState.queryCount {n : ℕ} : RunState n → ℕ
  | .running _ transcript _ => transcript.1
  | .returned _ _ queries => queries

/-- Deterministic seeded replay; randomness is consumed only on a draw step.
Impossible queries are ruled out on reachable states by `Protocol.Legal`. -/
def Protocol.advance {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) : RunState n → RunState n
  | .returned h D q => .returned h D q
  | .running h transcript d =>
    match p.next h with
    | .inl (.inl req) =>
        let reply := (profile req.1).eval req.2.1 req.2.2
        .running (h.push (.inl (req, reply))) (transcript.push (.inl (req, reply))) d
    | .inl (.inr req) =>
        let reply := policy.reply (transcript, req)
        .running (h.push (.inr (.inl (req, reply)))) (transcript.push (.inr (req, reply))) d
    | .inr (.inl ()) => .running (h.push (.inr (.inr (seed d)))) transcript (d + 1)
    | .inr (.inr D) => .returned h D transcript.1

def Protocol.runFrom {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (initial : RunState n) : ℕ → RunState n
  | 0 => initial
  | t + 1 => p.advance profile policy seed (p.runFrom profile policy seed initial t)

def Protocol.run {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) : ℕ → RunState n :=
  p.runFrom profile policy seed (.running History.empty QueryHistory.empty 0)

def Protocol.Legal {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n) : Prop :=
  ∀ seed t h transcript d, p.run profile policy seed t = .running h transcript d →
    match p.next h with
    | .inl (.inl req) => req.2.1 ≤ req.2.2
    | .inl (.inr req) => req.Feasible profile
    | .inr _ => True

/-- There is a successful return for every tape, with no common time cutoff. -/
def Protocol.Solves {n : ℕ} (p : Protocol n) (kind : Kind)
    (accept : History n → Division n → Prop) : Prop :=
  ∀ profile policy, policy.Legal profile →
    p.Legal profile policy ∧
    ∀ seed, ∃ t h D q, p.run profile policy seed t = .returned h D q ∧
      D.Complete ∧ D.Proportional kind profile ∧ accept h D

/-- Count only individual evaluation and cut queries, not draws or computation. -/
def Protocol.queryCost {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) : ℝ≥0∞ :=
  ⨆ t : ℕ, ((p.run profile policy seed t).queryCount : ℝ≥0∞)

def Protocol.expectedQueries {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) : ℝ≥0∞ :=
  ∫⁻ seed, p.queryCost profile policy seed ∂seedLaw

def History.HasCut {n : ℕ} (h : History n) (x : Point) : Prop :=
  ∃ j : Fin h.1, ∃ q : CutQuery n, h.2 j = .inr (.inl (q, x))

/-- The manuscript's extra upper-protocol guarantee concerns actual piece boundaries. -/
def Division.BoundariesFromCuts {n : ℕ} (D : Division n) (h : History n) : Prop :=
  ∀ i x, (0 : ℝ) < x.val → x.val < 1 → x ∈ frontier (D.piece i) → h.HasCut x

end FairDivision.Cake
