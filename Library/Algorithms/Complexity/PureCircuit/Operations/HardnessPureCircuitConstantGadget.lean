import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolGateSemantics

/-!
# Forcing Boolean constants with the Pure-Circuit basis

The source Boolean circuit has constant gates, while Pure-Circuit has
only NOT, NOR, and PURIFY. One PURIFY gate guarantees a pure output on
at least one of its two branches. On a pure branch, `NOR(b, NOT b)` is
forced to zero. A robust AND of the two branch tests is therefore zero
even if the other branch is garbage. A final NOT forces one. This local
semantic proof makes no purity assumption on the PURIFY input.

The global source compiler must allocate distinct wires, prove local
gate well-formedness and producer uniqueness, and count these gates.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One branch's contradiction test is zero whenever that branch is pure. -/
theorem pureCircuitContradictionZero_of_pure
    {n : ℕ} (x : Fin n → PureValue)
    (branch complement output : Fin n)
    (hneg : (PureGate.neg branch complement).IsSatisfied x)
    (hnor : (PureGate.nor branch complement output).IsSatisfied x)
    (hpure : (x branch).IsPure) :
    x output = .zero := by
  rcases hpure with hzero | hone
  · have hcomp : x complement = .one := hneg.1 hzero
    exact hnor.2 (Or.inr hcomp)
  · exact hnor.2 (Or.inl hone)

/-- A fixed nine-gate local network produces a zero and a one on every
satisfying assignment, irrespective of its arbitrary input wire. -/
theorem pureCircuitConstantPair_of_purify
    {n : ℕ} (x : Fin n → PureValue)
    (input left right leftNeg rightNeg leftTest rightTest
      leftTestNeg rightTestNeg zeroWire oneWire : Fin n)
    (hpurify :
      (PureGate.purify input left right).IsSatisfied x)
    (hleftNeg :
      (PureGate.neg left leftNeg).IsSatisfied x)
    (hrightNeg :
      (PureGate.neg right rightNeg).IsSatisfied x)
    (hleftTest :
      (PureGate.nor left leftNeg leftTest).IsSatisfied x)
    (hrightTest :
      (PureGate.nor right rightNeg rightTest).IsSatisfied x)
    (hleftTestNeg :
      (PureGate.neg leftTest leftTestNeg).IsSatisfied x)
    (hrightTestNeg :
      (PureGate.neg rightTest rightTestNeg).IsSatisfied x)
    (hand :
      (PureGate.nor leftTestNeg rightTestNeg zeroWire).IsSatisfied x)
    (hone :
      (PureGate.neg zeroWire oneWire).IsSatisfied x) :
    x zeroWire = .zero ∧ x oneWire = .one := by
  have hbranch : x leftTest = .zero ∨ x rightTest = .zero := by
    rcases hpurify.1 with hleft | hright
    · exact Or.inl
        (pureCircuitContradictionZero_of_pure
          x left leftNeg leftTest hleftNeg hleftTest hleft)
    · exact Or.inr
        (pureCircuitContradictionZero_of_pure
          x right rightNeg rightTest hrightNeg hrightTest hright)
  have hrobust := robustAnd_of_neg_neg_nor
    leftTest rightTest leftTestNeg rightTestNeg zeroWire x
      hleftTestNeg hrightTestNeg hand
  have hzero : x zeroWire = .zero := hrobust.1 hbranch
  exact ⟨hzero, hone.1 hzero⟩

end FairDivision.FE.Hardness
