import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutPath

/-!
# Sink closure for the Pure-Circuit fanout compiler

After the fanout combs are inserted, every old wire has a dedicated unused
sink leaf. A left-comb of NOR gates consumes these leaves once each, starting
from the output of a fresh NOT gate. A second NOT gate sends the comb root
back to the first NOT input. The resulting cycle need not be Boolean; its
values have no role in the decoder.

Using a left-comb gives one NOR output per original sink wire. The generic
`FanoutPath.edges_inputs_and_terminal` identity proves that each accumulator
wire is consumed by the next NOR gate or by the final NOT gate, exactly once.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A binary NOR tree with the output wire named at each internal node. -/
inductive NorNodeTree (n : ℕ) where
  | leaf (wire : Fin n)
  | branch (wire : Fin n) (left right : NorNodeTree n)
  deriving Repr

namespace NorNodeTree

variable {n gates : ℕ}

/-- The output wire of the root gate, or the wire of a one-leaf tree. -/
def root : NorNodeTree n → Fin n
  | .leaf u => u
  | .branch u _ _ => u

/-- Input leaves consumed by the NOR comb. -/
def leaves : NorNodeTree n → List (Fin n)
  | .leaf u => [u]
  | .branch _ l r => l.leaves ++ r.leaves

/-- Number of NOR gates in the tree. -/
def branchCount : NorNodeTree n → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + l.branchCount + r.branchCount

/-- Each branch is an actual NOR gate in a finite circuit. -/
def Gated (C : PureCircuit n gates) : NorNodeTree n → Prop
  | .leaf _ => True
  | .branch u l r =>
      (∃ g : Fin gates, C.gate g = .nor l.root r.root u) ∧
      l.Gated C ∧ r.Gated C

end NorNodeTree

namespace SinkComb

variable {α : Type*} {m : ℕ}

/-- Left-comb of NOR gates: at occurrence `a`, consume the old accumulator
and `sink a`, then produce `out a`. -/
def named (out sink : α → Fin m) :
    NorNodeTree m → List α → NorNodeTree m
  | acc, [] => acc
  | acc, a :: tail =>
      named out sink (.branch (out a) acc (.leaf (sink a))) tail

/-- The root after the comb is the final accumulator in the same generic
path recursion used for PURIFY fanout. -/
theorem named_root (out sink : α → Fin m)
    (acc : NorNodeTree m) (sinks : List α) :
    (named out sink acc sinks).root =
      FanoutPath.terminal acc.root out sinks := by
  induction sinks generalizing acc with
  | nil => rfl
  | cons a tail ih =>
      simpa [named, FanoutPath.terminal, NorNodeTree.root] using
        ih (.branch (out a) acc (.leaf (sink a)))

/-- Every listed sink is consumed once, after the initial accumulator leaf. -/
theorem named_leaves (out sink : α → Fin m)
    (acc : NorNodeTree m) (sinks : List α) :
    (named out sink acc sinks).leaves =
      acc.leaves ++ sinks.map sink := by
  induction sinks generalizing acc with
  | nil => simp [named]
  | cons a tail ih =>
      simpa [named, NorNodeTree.leaves, List.append_assoc] using
        ih (.branch (out a) acc (.leaf (sink a)))

/-- The sink comb adds exactly one NOR gate per old wire. -/
theorem named_branchCount (out sink : α → Fin m)
    (acc : NorNodeTree m) (sinks : List α) :
    (named out sink acc sinks).branchCount =
      acc.branchCount + sinks.length := by
  induction sinks generalizing acc with
  | nil => simp [named]
  | cons a tail ih =>
      simpa [named, NorNodeTree.branchCount, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using
        ih (.branch (out a) acc (.leaf (sink a)))

/-- Exactly the NOR gates along this accumulator path are present.
The premise has one branch per listed sink and requires no gates for
unreachable accumulator values. -/
def BranchesPresent {gates : ℕ}
    (C : PureCircuit m gates) (out sink : α → Fin m) :
    NorNodeTree m → List α → Prop
  | _, [] => True
  | acc, a :: tail =>
      (∃ g : Fin gates,
        C.gate g = .nor acc.root (sink a) (out a)) ∧
      BranchesPresent C out sink
        (.branch (out a) acc (.leaf (sink a))) tail

/-- The actual listed NOR branches make the sink comb gated. -/
theorem named_gated {gates : ℕ}
    (C : PureCircuit m gates)
    (out sink : α → Fin m)
    (acc : NorNodeTree m) (sinks : List α) :
    acc.Gated C → BranchesPresent C out sink acc sinks →
      (named out sink acc sinks).Gated C := by
  induction sinks generalizing acc with
  | nil =>
      intro hacc _
      exact hacc
  | cons a tail ih =>
      intro hacc hbranch
      obtain ⟨hhere, htail⟩ := hbranch
      apply ih (.branch (out a) acc (.leaf (sink a)))
      · exact ⟨hhere, hacc, trivial⟩
      · exact htail

/-- Every sink accumulator has exactly one downstream use in the named
NOR comb or in the final closing NOT gate. -/
theorem accumulator_incidence (first : Fin m) (out : α → Fin m)
    (sinks : List α) :
    (FanoutPath.edges first out sinks).map Prod.snd ++
        [FanoutPath.terminal first out sinks] =
      first :: sinks.map out :=
  FanoutPath.edges_inputs_and_terminal first out sinks

end SinkComb
end FairDivision.FE.Hardness
