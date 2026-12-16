import Mathlib

/-! Binary encodings and finite-control stack machines with an output stream. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

abbrev Word := List Bool
def natBits (n : ℕ) : Word := n.bits
def frame (w : Word) : Word := List.replicate w.length true ++ (false :: w)
def pack (ws : List Word) : Word := ws.flatMap frame
def ratBits (x : ℚ) : Word :=
  pack [[decide (x < 0)], natBits x.num.natAbs, natBits x.den]
def tab {n : ℕ} (f : Fin n → Word) : Word := pack (List.ofFn f)
def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

inductive StackAction where
  | keep
  | pop
  | push (b : Bool)

def StackAction.apply : StackAction → Word → Word
  | .keep, w => w
  | .pop, w => w.tail
  | .push b, w => b :: w

/-- Each transition observes all stack tops and a fresh symbol. It changes each stack
by at most one bit, emits at most one bit, and may halt by returning no next state. -/
structure Program (Symbol : Type) where
  states : ℕ
  extra : ℕ
  start : Fin states
  step : Fin states → (Fin (extra + 1) → Option Bool) → Symbol →
    Option (Fin states) × (Fin (extra + 1) → StackAction) × Option Bool

abbrev Machine := Program Unit
abbrev RandomMachine := Program Bool

structure Config {S : Type} (M : Program S) where
  state : Option (Fin M.states)
  workStacks : Fin (M.extra + 1) → Word
  revOut : Word

def advance {S : Type} {M : Program S} (c : Config M) (s : S) : Config M :=
  match c.state with
  | none => c
  | some q =>
    let a := M.step q (fun i => (c.workStacks i).head?) s
    ⟨a.1, fun i => (a.2.1 i).apply (c.workStacks i), a.2.2.toList ++ c.revOut⟩

/-- A halted state is absorbing. The input is initially on stack zero. -/
def execute {S : Type} (M : Program S) (input : Word) (symbols : List S) : Config M :=
  symbols.foldl advance ⟨some M.start, fun i => if i.val = 0 then input else [], []⟩

def Runs (M : Machine) (input output : Word) (time : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) ≤ time ∧
    let c := execute M input (List.replicate t ())
    c.state = none ∧ c.revOut.reverse = output

def Poly {X : Type} (enc : X → Word) (post : X → Word → Prop) : Prop :=
  ∃ (M : Machine) (C d : ℕ), ∀ x, ∃ w,
    Runs M (enc x) w ((C : ℝ) * ((enc x).length + 1 : ℝ) ^ d) ∧ post x w

open Classical in
def coinMass (M : RandomMachine) (input : Word) (t : ℕ) (P : Config M → Prop) : ℝ≥0∞ :=
  (∑ b : Fin t → Bool, if P (execute M input (List.ofFn b)) then (1 : ℝ≥0∞) else 0) /
    (2 : ℝ≥0∞) ^ t

/-- The increasing limit of the event probabilities by finite deadlines. -/
def Mass (M : RandomMachine) (input : Word) (event : Word → Prop) : ℝ :=
  (⨆ t : ℕ, coinMass M input t (fun c => c.state = none ∧ event c.revOut.reverse)).toReal

/-- The tail sum includes the cost of nontermination. -/
def MeanTime (M : RandomMachine) (input : Word) : ℝ≥0∞ :=
  ∑' t : ℕ, coinMass M input t (fun c => c.state ≠ none)

def HaltsBy (M : RandomMachine) (input : Word) (bound : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) ≤ bound ∧ ∀ b : Fin t → Bool,
    (execute M input (List.ofFn b)).state = none

end SantaClaus
