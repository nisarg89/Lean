import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolGateSemantics
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore

/-!
# A fixed nine-gate Pure-Circuit block for each Boolean gate

Every Boolean gate uses nine fresh output wires. Each binary gate first
copies its two arguments onto distinct fresh wires, even when both
arguments name the same earlier source gate. Thus every NOR gadget has
distinct named inputs as required by PureGate.WellFormed. Unused positions
are filled by successive NOT gates, so every allocated wire has one
producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The output produced by a source Boolean gate in its nine-wire block. -/
def boolGateBlockOutput {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (out : Fin 9 → Fin wires) : Fin wires :=
  match gate with
  | .input _ => out 1
  | .constant _ => out 0
  | .negate _ => out 0
  | .conj _ _ => out 6
  | .disj _ _ => out 5
  | .exclusiveOr _ _ => out 8

/-- Exactly the earlier Boolean-gate values used by a local block. -/
def boolGateReads {inputs gates : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (j : Fin gates) : Prop :=
  match gate with
  | .input _ => False
  | .constant _ => False
  | .negate k => j = k
  | .conj k l => j = k ∨ j = l
  | .disj k l => j = k ∨ j = l
  | .exclusiveOr k l => j = k ∨ j = l

/-- The one external input read by an input gate, if any. -/
def boolGateUsesInput {inputs gates : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (j : Fin inputs) : Prop :=
  match gate with
  | .input k => j = k
  | _ => False

/-- The actual nine-gate table. The two constant wires are furnished by
one global constant gadget; the input and earlier-gate wires are supplied
by the surrounding source circuit. -/
def boolGateBlock {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires) : Fin 9 → PureGate wires :=
  match gate with
  | .input j => fun slot =>
      if slot = 0 then .neg (input j) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (out 1) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .neg (out 3) (out 4)
      else if slot = 5 then .neg (out 4) (out 5)
      else if slot = 6 then .neg (out 5) (out 6)
      else if slot = 7 then .neg (out 6) (out 7)
      else .neg (out 7) (out 8)
  | .constant b => fun slot =>
      if slot = 0 then .neg (if b then zero else one) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (out 1) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .neg (out 3) (out 4)
      else if slot = 5 then .neg (out 4) (out 5)
      else if slot = 6 then .neg (out 5) (out 6)
      else if slot = 7 then .neg (out 6) (out 7)
      else .neg (out 7) (out 8)
  | .negate j => fun slot =>
      if slot = 0 then .neg (previous j) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (out 1) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .neg (out 3) (out 4)
      else if slot = 5 then .neg (out 4) (out 5)
      else if slot = 6 then .neg (out 5) (out 6)
      else if slot = 7 then .neg (out 6) (out 7)
      else .neg (out 7) (out 8)
  | .conj j k => fun slot =>
      if slot = 0 then .neg (previous j) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (previous k) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .neg (out 1) (out 4)
      else if slot = 5 then .neg (out 3) (out 5)
      else if slot = 6 then .nor (out 4) (out 5) (out 6)
      else if slot = 7 then .neg (out 6) (out 7)
      else .neg (out 7) (out 8)
  | .disj j k => fun slot =>
      if slot = 0 then .neg (previous j) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (previous k) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .nor (out 1) (out 3) (out 4)
      else if slot = 5 then .neg (out 4) (out 5)
      else if slot = 6 then .neg (out 5) (out 6)
      else if slot = 7 then .neg (out 6) (out 7)
      else .neg (out 7) (out 8)
  | .exclusiveOr j k => fun slot =>
      if slot = 0 then .neg (previous j) (out 0)
      else if slot = 1 then .neg (out 0) (out 1)
      else if slot = 2 then .neg (previous k) (out 2)
      else if slot = 3 then .neg (out 2) (out 3)
      else if slot = 4 then .nor (out 1) (out 3) (out 4)
      else if slot = 5 then .nor (out 1) (out 4) (out 5)
      else if slot = 6 then .nor (out 3) (out 4) (out 6)
      else if slot = 7 then .nor (out 5) (out 6) (out 7)
      else .neg (out 7) (out 8)

/-- The local table, when satisfied, computes the source Boolean gate
from pure values on its named inputs. The filler gates do not affect the
selected output. -/
theorem boolGateBlock_output
    {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (value : Fin wires → PureValue)
    (inputBits : Fin inputs → Bool)
    (previousBits : Fin gates → Bool)
    (hzero : value zero = .zero)
    (hone : value one = .one)
    (hinput : ∀ j, boolGateUsesInput gate j →
      value (input j) = pureBit (inputBits j))
    (hprevious : ∀ j, boolGateReads gate j →
      value (previous j) = pureBit (previousBits j))
    (hsat : ∀ slot : Fin 9,
      (boolGateBlock gate input previous zero one out slot).IsSatisfied value) :
    value (boolGateBlockOutput gate out) =
      pureBit (match gate with
        | .input j => inputBits j
        | .constant b => b
        | .negate j => !(previousBits j)
        | .conj j k => previousBits j && previousBits k
        | .disj j k => previousBits j || previousBits k
        | .exclusiveOr j k => Bool.xor (previousBits j) (previousBits k)) := by
  cases gate with
  | input j =>
      have h0 : (PureGate.neg (input j) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      have h1 : (PureGate.neg (out 0) (out 1)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 1
      simpa [boolGateBlockOutput] using
        pureCircuitCopy_of_pureInput value
          (input j) (out 0) (out 1) (inputBits j)
          (hinput j (by simp [boolGateUsesInput])) h0 h1
  | constant b =>
      have h0 : (PureGate.neg (if b then zero else one) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      cases b with
      | false =>
          have hout := pureCircuitNeg_of_pureInput value
            one (out 0) true (by simpa [pureBit] using hone)
            (by simpa using h0)
          simpa [boolGateBlockOutput, pureBit] using hout
      | true =>
          have hout := pureCircuitNeg_of_pureInput value
            zero (out 0) false (by simpa [pureBit] using hzero)
            (by simpa using h0)
          simpa [boolGateBlockOutput, pureBit] using hout
  | negate j =>
      have h0 : (PureGate.neg (previous j) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      simpa [boolGateBlockOutput] using
        pureCircuitNeg_of_pureInput value
          (previous j) (out 0) (previousBits j)
          (hprevious j (by simp [boolGateReads])) h0
  | conj j k =>
      have h0 : (PureGate.neg (previous j) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      have h1 : (PureGate.neg (out 0) (out 1)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 1
      have h2 : (PureGate.neg (previous k) (out 2)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 2
      have h3 : (PureGate.neg (out 2) (out 3)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 3
      have h4 : (PureGate.neg (out 1) (out 4)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 4
      have h5 : (PureGate.neg (out 3) (out 5)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 5
      have h6 : (PureGate.nor (out 4) (out 5) (out 6)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 6
      have hj := pureCircuitCopy_of_pureInput value
        (previous j) (out 0) (out 1) (previousBits j)
        (hprevious j (by simp [boolGateReads])) h0 h1
      have hk := pureCircuitCopy_of_pureInput value
        (previous k) (out 2) (out 3) (previousBits k)
        (hprevious k (by simp [boolGateReads])) h2 h3
      simpa [boolGateBlockOutput] using
        pureCircuitAnd_of_pureInputs value
          (out 1) (out 3) (out 4) (out 5) (out 6)
          (previousBits j) (previousBits k)
          hj hk h4 h5 h6
  | disj j k =>
      have h0 : (PureGate.neg (previous j) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      have h1 : (PureGate.neg (out 0) (out 1)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 1
      have h2 : (PureGate.neg (previous k) (out 2)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 2
      have h3 : (PureGate.neg (out 2) (out 3)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 3
      have h4 : (PureGate.nor (out 1) (out 3) (out 4)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 4
      have h5 : (PureGate.neg (out 4) (out 5)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 5
      have hj := pureCircuitCopy_of_pureInput value
        (previous j) (out 0) (out 1) (previousBits j)
        (hprevious j (by simp [boolGateReads])) h0 h1
      have hk := pureCircuitCopy_of_pureInput value
        (previous k) (out 2) (out 3) (previousBits k)
        (hprevious k (by simp [boolGateReads])) h2 h3
      simpa [boolGateBlockOutput] using
        pureCircuitOr_of_pureInputs value
          (out 1) (out 3) (out 4) (out 5)
          (previousBits j) (previousBits k)
          hj hk h4 h5
  | exclusiveOr j k =>
      have h0 : (PureGate.neg (previous j) (out 0)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 0
      have h1 : (PureGate.neg (out 0) (out 1)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 1
      have h2 : (PureGate.neg (previous k) (out 2)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 2
      have h3 : (PureGate.neg (out 2) (out 3)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 3
      have h4 : (PureGate.nor (out 1) (out 3) (out 4)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 4
      have h5 : (PureGate.nor (out 1) (out 4) (out 5)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 5
      have h6 : (PureGate.nor (out 3) (out 4) (out 6)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 6
      have h7 : (PureGate.nor (out 5) (out 6) (out 7)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 7
      have h8 : (PureGate.neg (out 7) (out 8)).IsSatisfied value := by
        simpa [boolGateBlock] using hsat 8
      have hj := pureCircuitCopy_of_pureInput value
        (previous j) (out 0) (out 1) (previousBits j)
        (hprevious j (by simp [boolGateReads])) h0 h1
      have hk := pureCircuitCopy_of_pureInput value
        (previous k) (out 2) (out 3) (previousBits k)
        (hprevious k (by simp [boolGateReads])) h2 h3
      simpa [boolGateBlockOutput] using
        pureCircuitXor_of_pureInputs value
          (out 1) (out 3) (out 4) (out 5) (out 6) (out 7) (out 8)
          (previousBits j) (previousBits k)
          hj hk h4 h5 h6 h7 h8

end FairDivision.FE.Hardness
