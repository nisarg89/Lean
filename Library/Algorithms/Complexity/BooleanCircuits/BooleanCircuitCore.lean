import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Finite Boolean straight-line circuits for FE's End-of-Line reduction

A circuit is a finite indexed sequence of constant, input, and Boolean gates.
Each internal gate may refer only to earlier gates. Evaluation is total; an
invalid backward reference evaluates to `false`, while `WellScoped` rules it
out for certificates. Gate count is explicit and can later be related to a
binary serialization and polynomial construction cost.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Boolean gates over a fixed input arity and a finite gate address space. -/
inductive BoolGate (inputs gates : ℕ) where
  | input (j : Fin inputs)
  | constant (b : Bool)
  | negate (j : Fin gates)
  | conj (j k : Fin gates)
  | disj (j k : Fin gates)
  | exclusiveOr (j k : Fin gates)
  deriving DecidableEq, Repr

/-- Every internal reference of a gate at address `i` is earlier than `i`. -/
def BoolGate.WellScoped {inputs gates : ℕ}
    (i : Fin gates) : BoolGate inputs gates → Prop
  | .input _ => True
  | .constant _ => True
  | .negate j => j.val < i.val
  | .conj j k => j.val < i.val ∧ k.val < i.val
  | .disj j k => j.val < i.val ∧ k.val < i.val
  | .exclusiveOr j k => j.val < i.val ∧ k.val < i.val

/-- A finite straight-line circuit with named input and output bits. -/
structure BoolCircuit (inputs outputs gates : ℕ) where
  gate : Fin gates → BoolGate inputs gates
  output : Fin outputs → Fin gates

/-- The circuit's address order is acyclic. -/
def BoolCircuit.WellScoped {inputs outputs gates : ℕ}
    (C : BoolCircuit inputs outputs gates) : Prop :=
  ∀ i, (C.gate i).WellScoped i

/-- Total gate evaluation by address recursion. Invalid forward references
return false; a well-scoped certificate never takes those branches. -/
def BoolCircuit.evalGate {inputs outputs gates : ℕ}
    (C : BoolCircuit inputs outputs gates)
    (x : Fin inputs → Bool) (i : Fin gates) : Bool :=
  match C.gate i with
  | .input j => x j
  | .constant b => b
  | .negate j =>
      if hj : j.val < i.val then
        !(C.evalGate x j)
      else false
  | .conj j k =>
      if hj : j.val < i.val then
        if hk : k.val < i.val then
          C.evalGate x j && C.evalGate x k
        else false
      else false
  | .disj j k =>
      if hj : j.val < i.val then
        if hk : k.val < i.val then
          C.evalGate x j || C.evalGate x k
        else false
      else false
  | .exclusiveOr j k =>
      if hj : j.val < i.val then
        if hk : k.val < i.val then
          Bool.xor (C.evalGate x j) (C.evalGate x k)
        else false
      else false
termination_by i.val
decreasing_by
  all_goals assumption

/-- The word computed by all designated output gates. -/
def BoolCircuit.eval {inputs outputs gates : ℕ}
    (C : BoolCircuit inputs outputs gates)
    (x : Fin inputs → Bool) : Fin outputs → Bool :=
  fun o => C.evalGate x (C.output o)

/-- A typed pair of successor/predecessor circuits on fixed-length words. -/
structure EOLCircuitPair (bits gatesSucc gatesPred : ℕ) where
  successor : BoolCircuit bits bits gatesSucc
  predecessor : BoolCircuit bits bits gatesPred
  successorScoped : successor.WellScoped
  predecessorScoped : predecessor.WellScoped

/-- Evaluation of an End-of-Line circuit pair gives finite word functions. -/
def EOLCircuitPair.successorFun {bits gs gp : ℕ}
    (C : EOLCircuitPair bits gs gp) :
    (Fin bits → Bool) → (Fin bits → Bool) :=
  C.successor.eval

/-- Evaluation of an End-of-Line circuit pair gives finite word functions. -/
def EOLCircuitPair.predecessorFun {bits gs gp : ℕ}
    (C : EOLCircuitPair bits gs gp) :
    (Fin bits → Bool) → (Fin bits → Bool) :=
  C.predecessor.eval

/-- Concrete gate count, before adding the bit cost of gate references. -/
def EOLCircuitPair.gateCount {bits gs gp : ℕ}
    (_C : EOLCircuitPair bits gs gp) : ℕ := gs + gp

end FairDivision.FE
