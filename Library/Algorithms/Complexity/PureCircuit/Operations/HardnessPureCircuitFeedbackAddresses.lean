import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConcreteLabelAssembly

/-!
# Exact old-wire addresses for selection feedback

The free unary root and its companion have two named NOT-cycle gates in
the preliminary array. The final feedback circuit replaces the
companion-producing gate's input with the selected sorted output; the
root-producing gate remains a NOT of that companion. These tags locate
the two gates and wires through the free-root, PURIFY, and Boolean-block
finite encodings.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Root wire address inside the full raw label-stage array. -/
def feedbackRootWire
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) :=
  boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (q * 2))
    ((q + 1) * C.correctedUnaryGates)
    (.inl (purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeUnaryRoot i))))

/-- Companion wire address inside the full raw label-stage array. -/
def feedbackCompanionWire
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * C.correctedUnaryGates) * 9) :=
  boolBlockWireCode
    ((12 + (N * M) * 2) + (N * M) * (q * 2))
    ((q + 1) * C.correctedUnaryGates)
    (.inl (purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeUnaryRootCompanion i))))

/-- Gate address that produces a unary root. -/
def feedbackRootGateAddress
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin
      (((11 + (N * M) * 2) + (N * M) * q) +
        ((q + 1) * C.correctedUnaryGates) * 9) :=
  boolBlockGateCode
    ((11 + (N * M) * 2) + (N * M) * q)
    ((q + 1) * C.correctedUnaryGates)
    (.inl (purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (i, false))))))

/-- Gate address that produces a root's companion. -/
def feedbackCompanionGateAddress
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin N × Fin M) :
    Fin
      (((11 + (N * M) * 2) + (N * M) * q) +
        ((q + 1) * C.correctedUnaryGates) * 9) :=
  boolBlockGateCode
    ((11 + (N * M) * 2) + (N * M) * q)
    ((q + 1) * C.correctedUnaryGates)
    (.inl (purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (i, true))))))

/-- The old root-producing gate is the second NOT of its cycle. -/
theorem freePurifyStrongSperner_root_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    (freePurifyStrongSpernerCircuit C hM q).gate
      (feedbackRootGateAddress C i) =
      .neg (feedbackCompanionWire C i)
        (feedbackRootWire C i) := by
  simp [freePurifyStrongSpernerCircuit,
    freePurifyParallelBoolCircuit,
    parallelBoolPureCircuit,
    feedbackRootGateAddress, feedbackRootWire,
    feedbackCompanionWire,
    boolBlockRawCircuit_base_gate,
    freePurifyCircuit, purifyChainRawCircuit_base_gate,
    freeRootBaseCircuit_root_gate,
    PureGate.mapWires]

/-- The old companion-producing gate is the first NOT of its cycle;
this is the gate whose input the feedback construction replaces. -/
theorem freePurifyStrongSperner_companion_gate
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    (freePurifyStrongSpernerCircuit C hM q).gate
      (feedbackCompanionGateAddress C i) =
      .neg (feedbackRootWire C i)
        (feedbackCompanionWire C i) := by
  simp [freePurifyStrongSpernerCircuit,
    freePurifyParallelBoolCircuit,
    parallelBoolPureCircuit,
    feedbackCompanionGateAddress, feedbackRootWire,
    feedbackCompanionWire,
    boolBlockRawCircuit_base_gate,
    freePurifyCircuit, purifyChainRawCircuit_base_gate,
    freeRootBaseCircuit_companion_gate,
    PureGate.mapWires]

/-- The two NOT gates copy a selected sorted value to its root
whenever that sorted value is pure. -/
theorem feedbackRoot_eq_sorted_of_pure
    {wires : ℕ}
    (value : Fin wires → PureValue)
    (sorted companion root : Fin wires)
    (hsorted : (value sorted).IsPure)
    (hfirst : (PureGate.neg sorted companion).IsSatisfied value)
    (hsecond : (PureGate.neg companion root).IsSatisfied value) :
    value root = value sorted := by
  rcases hsorted with hz | ho
  · have hcopy := pureCircuitCopy_of_pureInput
      value sorted companion root false
      (by simpa [pureBit] using hz) hfirst hsecond
    simpa [pureBit, hz] using hcopy
  · have hcopy := pureCircuitCopy_of_pureInput
      value sorted companion root true
      (by simpa [pureBit] using ho) hfirst hsecond
    simpa [pureBit, ho] using hcopy

end FairDivision.FE.Hardness
