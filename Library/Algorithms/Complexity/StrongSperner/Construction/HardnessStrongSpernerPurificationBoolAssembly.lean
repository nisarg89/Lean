import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelGoodCopy
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyCopyWire
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreePurifyAssembly

/-!
# Selected-copy labels from the actual free-root circuit

The manuscript gives every unary input a free root, purifies it into
numbered copies, and evaluates the same Boolean label circuit at all
copies. This module connects the concrete finite gate arrays. A solution
of the full array restricts to a solution of the purification prefix;
there are at least `K - NM` good copies; and every designated output
on each good copy is the correct Boolean label bit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A pure three-valued wire has a unique Boolean interpretation. -/
theorem PureValue.eq_pureBit_of_isPure (v : PureValue)
    (hv : v.IsPure) : v = pureBit (decide (v = .one)) := by
  rcases hv with hz | ho
  · simp [hz, pureBit]
  · simp [ho, pureBit]

/-- The copied base values of a full Boolean-block solution satisfy
all gates of the base circuit. -/
theorem boolBlockRawCircuit_base_solution
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (C : FairDivision.FE.BoolCircuit inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (value : Fin (baseWires + boolGates * 9) → PureValue)
    (hvalue : (boolBlockRawCircuit base C input zero one).IsSolution value) :
    base.IsSolution
      (fun u => value (boolBlockWireCode baseWires boolGates (.inl u))) := by
  intro gate
  have hgate := hvalue
    (boolBlockGateCode baseGates boolGates (.inl gate))
  rw [boolBlockRawCircuit_base_gate] at hgate
  exact (PureGate.mapWires_satisfied
    (fun u => boolBlockWireCode baseWires boolGates (.inl u))
    value (base.gate gate)).mp hgate

/-- The complete raw circuit consisting of free unary roots, their
purification chains, and the parallel Boolean label circuit. -/
def freePurifyParallelBoolCircuit
    (N M q outputs gates : ℕ)
    (C : FairDivision.FE.BoolCircuit (N * M) outputs gates) :
    PureCircuit
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * gates) * 9)
      (((11 + (N * M) * 2) + (N * M) * q) +
        ((q + 1) * gates) * 9) :=
  parallelBoolPureCircuit (q + 1) (freePurifyCircuit N M q) C
    (fun copy j => freePurifyCopyWire
      (finProdFinEquiv.symm j) copy)
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M)))
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M)))

/-- The full concrete gate array retains unique producers. -/
theorem freePurifyParallelBoolCircuit_producerWellFormed
    (N M q outputs gates : ℕ)
    (C : FairDivision.FE.BoolCircuit (N * M) outputs gates)
    (hC : C.WellScoped) :
    (freePurifyParallelBoolCircuit N M q outputs gates C).ProducerWellFormed := by
  exact parallelBoolPureCircuit_producerWellFormed
    (q + 1) (freePurifyCircuit N M q)
    (freePurifyCircuit_producerWellFormed N M q)
    C hC
    (fun copy j => freePurifyCopyWire
      (finProdFinEquiv.symm j) copy)
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M)))
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M)))

/-- Extract the purification-prefix values from a solution of the
entire array. -/
def freePurifyParallelBaseValues
    {N M q outputs gates : ℕ}
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * gates) * 9) → PureValue) :
    Fin ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue :=
  fun u => value
    (boolBlockWireCode
      ((12 + (N * M) * 2) + (N * M) * (q * 2))
      ((q + 1) * gates) (.inl u))

/-- Every solution of the full array retains the purification-stage
solution and its cardinality bound on good copy indices. -/
theorem freePurifyParallelBoolCircuit_goodCopies
    {N M q outputs gates : ℕ}
    (C : FairDivision.FE.BoolCircuit (N * M) outputs gates)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * gates) * 9) → PureValue)
    (hvalue : (freePurifyParallelBoolCircuit
      N M q outputs gates C).IsSolution value) :
    (freePurifyCircuit N M q).IsSolution
      (freePurifyParallelBaseValues (outputs := outputs) value) ∧
    (q + 1) - N * M ≤
      (goodPurificationCopies (q + 1)
        (purifyChainFamilyCopies
          (purifyChainStageWire freeUnaryRoot)
          purifyChainLeafWire
          (freePurifyParallelBaseValues (outputs := outputs) value))).card := by
  have hbase : (freePurifyCircuit N M q).IsSolution
      (freePurifyParallelBaseValues (outputs := outputs) value) := by
    exact boolBlockRawCircuit_base_solution
      (freePurifyCircuit N M q)
      (parallelBoolCircuit (q + 1) C)
      (fun ix =>
        let pair : Fin (q + 1) × Fin (N * M) :=
          finProdFinEquiv.symm ix
        freePurifyCopyWire (finProdFinEquiv.symm pair.2) pair.1)
      (purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeRootZero N M)))
      (purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeRootOne N M))) value hvalue
  exact ⟨hbase,
    freePurifyCircuit_goodCopies_card_ge
      N M q (freePurifyParallelBaseValues (outputs := outputs) value) hbase⟩

/-- Each output bit at a good copy is the label circuit's output on
that copy's pure unary digits. -/
theorem freePurifyParallelBoolCircuit_goodCopy_output
    {N M q outputs gates : ℕ}
    (C : FairDivision.FE.BoolCircuit (N * M) outputs gates)
    (hC : C.WellScoped)
    (value : Fin
      (((12 + (N * M) * 2) + (N * M) * (q * 2)) +
        ((q + 1) * gates) * 9) → PureValue)
    (hvalue : (freePurifyParallelBoolCircuit
      N M q outputs gates C).IsSolution value)
    (copy : Fin (q + 1))
    (hgood : copy ∈ goodPurificationCopies (q + 1)
      (purifyChainFamilyCopies
        (purifyChainStageWire freeUnaryRoot)
        purifyChainLeafWire
        (freePurifyParallelBaseValues (outputs := outputs) value)))
    (o : Fin outputs) :
    value (boolBlockGateWire
      (parallelBoolCircuit (q + 1) C)
      ((parallelBoolCircuit (q + 1) C).output
        (finProdFinEquiv (copy, o)))) =
      pureBit (C.eval
        (fun j =>
          decide (freePurifyParallelBaseValues (outputs := outputs) value
            (freePurifyCopyWire (finProdFinEquiv.symm j) copy) = .one))
        o) := by
  let baseValue := freePurifyParallelBaseValues (outputs := outputs) value
  let bits : Fin (N * M) → Bool := fun j =>
    decide (baseValue (freePurifyCopyWire (finProdFinEquiv.symm j) copy) = .one)
  have hinput : ∀ j : Fin (N * M),
      value (boolBlockWireCode
        ((12 + (N * M) * 2) + (N * M) * (q * 2))
        ((q + 1) * gates)
        (.inl (freePurifyCopyWire
          (finProdFinEquiv.symm j) copy))) =
        pureBit (bits j) := by
    intro j
    have hpure :
        (purifyChainFamilyCopies
          (purifyChainStageWire freeUnaryRoot)
          purifyChainLeafWire baseValue
          (finProdFinEquiv.symm j) copy).IsPure :=
      (Finset.mem_filter.mp hgood).2 (finProdFinEquiv.symm j)
    have hpure' :
        (baseValue (freePurifyCopyWire
          (finProdFinEquiv.symm j) copy)).IsPure := by
      rw [freePurifyCopyWire_value baseValue
        (finProdFinEquiv.symm j) copy]
      exact hpure
    exact PureValue.eq_pureBit_of_isPure _ hpure'
  have hbase :=
    (freePurifyParallelBoolCircuit_goodCopies
      C value hvalue).1
  have hconstants :=
    freePurifyCircuit_constants N M q baseValue hbase
  have hout := parallelBoolPureCircuit_goodCopy_output
    (freePurifyCircuit N M q) C hC
    (fun k j => freePurifyCopyWire
      (finProdFinEquiv.symm j) k)
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M)))
    (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M)))
    value hvalue copy bits hinput
    hconstants.1 hconstants.2 o
  simpa [bits, baseValue, freePurifyParallelBoolCircuit] using hout

end FairDivision.FE.Hardness
