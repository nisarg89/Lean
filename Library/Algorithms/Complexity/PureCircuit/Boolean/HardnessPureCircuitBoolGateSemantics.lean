import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBooleanGadgets
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore

/-!
# Pure-Circuit realization of Boolean gate values

On pure input wires, the three-valued Pure-Circuit NOT and NOR gates
force unique pure outputs. Short networks of these gates implement the
AND, OR, and XOR gates in the existing FE straight-line Boolean-circuit
language. These are semantic gadget lemmas; the later source compiler
must allocate distinct wires and produce the gate array with controlled
size and incidence.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Embed a Boolean value into the pure part of the three-valued
Pure-Circuit domain. -/
def pureBit : Bool → PureValue
  | false => .zero
  | true => .one

/-- Decode a pure three-valued wire to a Boolean bit. An impure wire
has no Boolean interpretation. -/
def PureValue.toBool? : PureValue → Option Bool
  | .zero => some false
  | .one => some true
  | .garbage => none

/-- Boolean embedding and partial decoding are exact inverses. -/
theorem PureValue.toBool?_pureBit (b : Bool) :
    (pureBit b).toBool? = some b := by
  cases b <;> rfl

/-- A wire decodes to a Boolean bit exactly when it has that pure value. -/
theorem PureValue.toBool?_eq_some_iff
    (v : PureValue) (b : Bool) :
    v.toBool? = some b ↔ v = pureBit b := by
  cases v <;> cases b <;> simp [PureValue.toBool?, pureBit]

/-- The embedded Boolean value is always pure. -/
theorem pureBit_isPure (b : Bool) : (pureBit b).IsPure := by
  cases b <;> simp [pureBit, PureValue.IsPure]

/-- A satisfied NOT gate on a pure input has the exact Boolean output. -/
theorem pureCircuitNeg_of_pureInput
    {n : ℕ} (x : Fin n → PureValue)
    (input output : Fin n) (b : Bool)
    (hinput : x input = pureBit b)
    (hgate : (PureGate.neg input output).IsSatisfied x) :
    x output = pureBit (!b) := by
  cases b with
  | false =>
      simpa [pureBit] using hgate.1 hinput
  | true =>
      simpa [pureBit] using hgate.2 hinput

/-- A satisfied NOR gate on two pure inputs has the Boolean NOR value. -/
theorem pureCircuitNor_of_pureInputs
    {n : ℕ} (x : Fin n → PureValue)
    (left right output : Fin n) (a b : Bool)
    (hleft : x left = pureBit a)
    (hright : x right = pureBit b)
    (hgate : (PureGate.nor left right output).IsSatisfied x) :
    x output = pureBit (!(a || b)) := by
  cases a with
  | false =>
      cases b with
      | false =>
          simpa [pureBit] using hgate.1 hleft hright
      | true =>
          simpa [pureBit] using hgate.2 (Or.inr hright)
  | true =>
      cases b with
      | false =>
          simpa [pureBit] using hgate.2 (Or.inl hleft)
      | true =>
          simpa [pureBit] using hgate.2 (Or.inl hleft)

/-- Two NOT gates copy a pure Boolean input to a fresh output wire.
This is the local realization of an input or wire-routing gate. -/
theorem pureCircuitCopy_of_pureInput
    {n : ℕ} (x : Fin n → PureValue)
    (input middle output : Fin n) (b : Bool)
    (hinput : x input = pureBit b)
    (hfirst : (PureGate.neg input middle).IsSatisfied x)
    (hsecond : (PureGate.neg middle output).IsSatisfied x) :
    x output = pureBit b := by
  have hmiddle := pureCircuitNeg_of_pureInput
    x input middle b hinput hfirst
  have hout := pureCircuitNeg_of_pureInput
    x middle output (!b) hmiddle hsecond
  simpa using hout

/-- One NOR and one NOT realize Boolean OR on pure input wires. -/
theorem pureCircuitOr_of_pureInputs
    {n : ℕ} (x : Fin n → PureValue)
    (left right middle output : Fin n) (a b : Bool)
    (hleft : x left = pureBit a)
    (hright : x right = pureBit b)
    (hnor : (PureGate.nor left right middle).IsSatisfied x)
    (hneg : (PureGate.neg middle output).IsSatisfied x) :
    x output = pureBit (a || b) := by
  have hmiddle := pureCircuitNor_of_pureInputs
    x left right middle a b hleft hright hnor
  have hout := pureCircuitNeg_of_pureInput
    x middle output (!(a || b)) hmiddle hneg
  simpa using hout

/-- Two input negations followed by NOR realize Boolean AND. -/
theorem pureCircuitAnd_of_pureInputs
    {n : ℕ} (x : Fin n → PureValue)
    (left right negLeft negRight output : Fin n) (a b : Bool)
    (hleft : x left = pureBit a)
    (hright : x right = pureBit b)
    (hnegLeft : (PureGate.neg left negLeft).IsSatisfied x)
    (hnegRight : (PureGate.neg right negRight).IsSatisfied x)
    (hnor : (PureGate.nor negLeft negRight output).IsSatisfied x) :
    x output = pureBit (a && b) := by
  have hnl := pureCircuitNeg_of_pureInput
    x left negLeft a hleft hnegLeft
  have hnr := pureCircuitNeg_of_pureInput
    x right negRight b hright hnegRight
  have hout := pureCircuitNor_of_pureInputs
    x negLeft negRight output (!a) (!b) hnl hnr hnor
  cases a <;> cases b <;> simpa [pureBit] using hout

/-- Four NOR gates followed by one NOT realize Boolean XOR. The
intermediate NOR of the two arms computes equivalence, so the last
NOT is essential. -/
theorem pureCircuitXor_of_pureInputs
    {n : ℕ} (x : Fin n → PureValue)
    (left right common leftArm rightArm equivalence output : Fin n)
    (a b : Bool)
    (hleft : x left = pureBit a)
    (hright : x right = pureBit b)
    (hcommon : (PureGate.nor left right common).IsSatisfied x)
    (hleftArm : (PureGate.nor left common leftArm).IsSatisfied x)
    (hrightArm : (PureGate.nor right common rightArm).IsSatisfied x)
    (hequivalence :
      (PureGate.nor leftArm rightArm equivalence).IsSatisfied x)
    (houtput : (PureGate.neg equivalence output).IsSatisfied x) :
    x output = pureBit (Bool.xor a b) := by
  have hc := pureCircuitNor_of_pureInputs
    x left right common a b hleft hright hcommon
  have hl := pureCircuitNor_of_pureInputs
    x left common leftArm a (!(a || b)) hleft hc hleftArm
  have hr := pureCircuitNor_of_pureInputs
    x right common rightArm b (!(a || b)) hright hc hrightArm
  have he := pureCircuitNor_of_pureInputs
    x leftArm rightArm equivalence
      (!(a || !(a || b)))
      (!(b || !(a || b))) hl hr hequivalence
  have ho := pureCircuitNeg_of_pureInput
    x equivalence output
      (!((!(a || !(a || b))) ||
        (!(b || !(a || b))))) he houtput
  cases a <;> cases b <;>
    simpa [pureBit, Bool.xor] using ho

end FairDivision.FE.Hardness
