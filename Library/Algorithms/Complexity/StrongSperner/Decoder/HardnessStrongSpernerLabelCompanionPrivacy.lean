import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockCompanionPrivacy
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyCopyCompanionPrivacy
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterAssembly
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConcreteLabelAssembly
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitFeedbackAddresses

/-!
# Private companions in the concrete label stage

The parallel Boolean simulator reads numbered PURIFY leaves and the
global constants. Those wires are all disjoint from the old unary
companions, and every new Boolean-block output has a fresh tag.
Consequently only the original two-NOT gates name each companion in
the complete label-stage array.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The embedded constant-zero wire is separate from every old
companion wire in the PURIFY array. -/
theorem freePurify_zero_ne_companion
    {N M q : ℕ}
    (i : Fin N × Fin M) :
    purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeRootZero N M)) ≠
      purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRootCompanion i)) := by
  intro h
  have htag := (purifyChainWireCode
    (12 + (N * M) * 2) N M q).injective h
  have hbase : freeRootZero N M =
      freeUnaryRootCompanion i := Sum.inl.inj htag
  exact freeUnaryRootCompanion_ne_constant i constantBaseZero
    hbase.symm

/-- The analogous constant-one wire is also separate. -/
theorem freePurify_one_ne_companion
    {N M q : ℕ}
    (i : Fin N × Fin M) :
    purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeRootOne N M)) ≠
      purifyChainWireCode (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRootCompanion i)) := by
  intro h
  have htag := (purifyChainWireCode
    (12 + (N * M) * 2) N M q).injective h
  have hbase : freeRootOne N M =
      freeUnaryRootCompanion i := Sum.inl.inj htag
  exact freeUnaryRootCompanion_ne_constant i constantBaseOne
    hbase.symm

/-- In the actual finite label-stage circuit, an old unary companion
appears only in its original two-NOT cycle. -/
theorem freePurifyStrongSperner_companion_private
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (i : Fin N × Fin M)
    (g : Fin (C.labelStageGates q))
    (hmem : feedbackCompanionWire C i ∈
      ((freePurifyStrongSpernerCircuit C hM q).gate g).inputs ∪
      ((freePurifyStrongSpernerCircuit C hM q).gate g).outputs) :
    g = feedbackRootGateAddress C i ∨
      g = feedbackCompanionGateAddress C i := by
  let B := parallelBoolCircuit (q + 1)
    (C.unaryCorrectedLabelCircuit hM)
  let base := freePurifyCircuit N M q
  let input : Fin ((q + 1) * (N * M)) →
      Fin ((12 + (N * M) * 2) + (N * M) * (q * 2)) :=
    fun ix =>
      let pair : Fin (q + 1) × Fin (N * M) :=
        finProdFinEquiv.symm ix
      freePurifyCopyWire (finProdFinEquiv.symm pair.2) pair.1
  let zero := purifyChainWireCode
    (12 + (N * M) * 2) N M q
    (.inl (freeRootZero N M))
  let one := purifyChainWireCode
    (12 + (N * M) * 2) N M q
    (.inl (freeRootOne N M))
  have hbase : ∀ j g,
      purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl (freeUnaryRootCompanion j)) ∈
        (base.gate g).inputs ∪ (base.gate g).outputs →
      g = purifyChainGateCode
          (11 + (N * M) * 2) N M q
          (.inl (freeRootGateCode N M (.inr (j, false)))) ∨
      g = purifyChainGateCode
          (11 + (N * M) * 2) N M q
          (.inl (freeRootGateCode N M (.inr (j, true)))) := by
    intro j g hj
    exact freePurifyCircuit_companion_private j g hj
  have hinput : ∀ j ix,
      input ix ≠ purifyChainWireCode
        (12 + (N * M) * 2) N M q
        (.inl (freeUnaryRootCompanion j)) := by
    intro j ix
    let pair : Fin (q + 1) × Fin (N * M) :=
      finProdFinEquiv.symm ix
    exact freePurifyCopyWire_ne_companion
      (finProdFinEquiv.symm pair.2) j pair.1
  have hprivate := boolBlockRawCircuit_companion_private
    base B input zero one
    (fun j => purifyChainWireCode
      (12 + (N * M) * 2) N M q
      (.inl (freeUnaryRootCompanion j)))
    (fun j => purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (j, false)))))
    (fun j => purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (j, true)))))
    hbase hinput
    (fun j => freePurify_zero_ne_companion j)
    (fun j => freePurify_one_ne_companion j)
    i g
  apply hprivate
  exact hmem

end FairDivision.FE.Hardness
