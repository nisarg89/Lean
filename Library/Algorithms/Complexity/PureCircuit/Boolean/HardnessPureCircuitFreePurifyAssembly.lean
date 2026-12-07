import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreeRootBaseProducer
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainArrayProducer

/-!
# Closed raw free-root and purification stage

The actual unary-root cycles and global constant gadget are followed by
one finite PURIFY chain per unary input. This gives a single raw source
circuit with the producer promise. Its solutions have the exact
`K - NM` good-copy bound used in the manuscript's selection proof.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The concrete raw source circuit up to the end of purification. -/
def freePurifyCircuit (N M q : ℕ) :
    PureCircuit
      ((12 + (N * M) * 2) + (N * M) * (q * 2))
      ((11 + (N * M) * 2) + (N * M) * q) :=
  purifyChainRawCircuit (freeRootBaseCircuit N M) freeUnaryRoot

/-- The combined finite array meets the raw source promise. -/
theorem freePurifyCircuit_producerWellFormed
    (N M q : ℕ) :
    (freePurifyCircuit N M q).ProducerWellFormed := by
  exact purifyChainRawCircuit_producerWellFormed
    (freeRootBaseCircuit N M)
    (freeRootBaseCircuit_producerWellFormed N M)
    freeUnaryRoot

/-- A solution of the combined finite array has at least `K - NM`
copy indices at which all unary inputs are pure. -/
theorem freePurifyCircuit_goodCopies_card_ge
    (N M q : ℕ)
    (value : Fin
      ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue)
    (hvalue : (freePurifyCircuit N M q).IsSolution value) :
    (q + 1) - N * M ≤
      (goodPurificationCopies (q + 1)
        (purifyChainFamilyCopies
          (purifyChainStageWire freeUnaryRoot)
          purifyChainLeafWire value)).card := by
  exact purifyChainRawCircuit_goodCopies_card_ge
    (freeRootBaseCircuit N M) freeUnaryRoot value hvalue

/-- All copies agree with a pure original unary root in the combined
actual circuit. -/
theorem freePurifyCircuit_copy_of_pureRoot
    (N M q : ℕ)
    (value : Fin
      ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue)
    (hvalue : (freePurifyCircuit N M q).IsSolution value)
    (i : Fin N × Fin M) (b : PureValue)
    (hb : b.IsPure)
    (hroot : value
      (purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRoot i))) = b)
    (k : Fin (q + 1)) :
    purifyChainFamilyCopies
      (purifyChainStageWire freeUnaryRoot)
      purifyChainLeafWire value i k = b := by
  exact purifyChainRawCircuit_copy_of_pureRoot
    (freeRootBaseCircuit N M) freeUnaryRoot
    value hvalue i b hb hroot k

/-- The global constant gadget remains forced after the purification
gates have been appended. -/
theorem freePurifyCircuit_constants
    (N M q : ℕ)
    (value : Fin
      ((12 + (N * M) * 2) + (N * M) * (q * 2)) → PureValue)
    (hvalue : (freePurifyCircuit N M q).IsSolution value) :
    value (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootZero N M))) = .zero ∧
    value (purifyChainWireCode (12 + (N * M) * 2) N M q
      (.inl (freeRootOne N M))) = .one := by
  have hbase : (freeRootBaseCircuit N M).IsSolution
      (fun u => value
        (purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl u))) := by
    intro g
    have hg := hvalue
      (purifyChainGateCode (11 + (N * M) * 2) N M q
        (.inl g))
    simp only [freePurifyCircuit] at hg
    rw [purifyChainRawCircuit_base_gate] at hg
    exact (PureGate.mapWires_satisfied
      (fun u => purifyChainWireCode
        (12 + (N * M) * 2) N M q (.inl u))
      value ((freeRootBaseCircuit N M).gate g)).mp hg
  exact freeRootBaseCircuit_constants
    (fun u => value
      (purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl u))) hbase

end FairDivision.FE.Hardness
