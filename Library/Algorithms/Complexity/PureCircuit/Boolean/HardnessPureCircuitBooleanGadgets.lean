import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparator

/-!
# Robust Boolean gates from the restricted Pure-Circuit basis

The DFHM sorting construction describes AND and OR gates, then replaces
them by the available NOT/NOR/PURIFY basis. These local semantic lemmas
show that the restricted NOT/NOR gates realize precisely the robust AND/OR
conditions needed by the comparator invariant. Fresh-node allocation and
incidence bounds are separate circuit-construction obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- NOR followed by NOT implements the robust three-valued OR. -/
theorem robustOr_of_nor_neg {n : ℕ}
    (a b intermediate output : Fin n) (x : Fin n → PureValue)
    (hnor : (PureGate.nor a b intermediate).IsSatisfied x)
    (hneg : (PureGate.neg intermediate output).IsSatisfied x) :
    RobustOr (x a) (x b) (x output) := by
  constructor
  · intro hone
    exact hneg.1 (hnor.2 hone)
  · intro ha hb
    exact hneg.2 (hnor.1 ha hb)

/-- Two input negations followed by NOR implement robust AND. -/
theorem robustAnd_of_neg_neg_nor {n : ℕ}
    (a b negA negB output : Fin n) (x : Fin n → PureValue)
    (hnegA : (PureGate.neg a negA).IsSatisfied x)
    (hnegB : (PureGate.neg b negB).IsSatisfied x)
    (hnor : (PureGate.nor negA negB output).IsSatisfied x) :
    RobustAnd (x a) (x b) (x output) := by
  constructor
  · intro hzero
    rcases hzero with ha | hb
    · exact hnor.2 (Or.inl (hnegA.1 ha))
    · exact hnor.2 (Or.inr (hnegB.1 hb))
  · intro ha hb
    exact hnor.1 (hnegA.2 ha) (hnegB.2 hb)

/-- Two NOT gates copy a pure input bit to a fresh output wire. The
selection stage only uses this when the sampled sorting output is pure. -/
theorem pureCopy_of_neg_neg {n : ℕ}
    (input middle output : Fin n) (x : Fin n → PureValue)
    (hfirst : (PureGate.neg input middle).IsSatisfied x)
    (hsecond : (PureGate.neg middle output).IsSatisfied x)
    (hpure : (x input).IsPure) :
    x output = x input := by
  rcases hpure with hzero | hone
  · have hmiddle : x middle = .one := hfirst.1 hzero
    exact (hsecond.2 hmiddle).trans hzero.symm
  · have hmiddle : x middle = .zero := hfirst.2 hone
    exact (hsecond.1 hmiddle).trans hone.symm

end FairDivision.FE.Hardness
