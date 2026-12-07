import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainArray
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockLocalWF
import Mathlib.Tactic

/-!
# Local port conditions of the actual PURIFY-chain array

A chain gate reads either an old root wire or an earlier continuation.
Its two outputs are fresh tags at the current gate address. This proves
all three required port inequalities, including the first and last
chain gates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A positive stage is precisely the continuation output of the
preceding chain gate. -/
theorem purifyChainStageWire_succ
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    purifyChainStageWire root i g.succ =
      purifyChainWireCode baseWires N M q
        (.inr (i, (g, true))) := by
  simp [purifyChainStageWire, Fin.succ]

/-- A chain gate does not read the leaf it produces. -/
theorem purifyChainStage_ne_leaf
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    purifyChainStageWire root i g.castSucc ≠
      purifyChainLeafWire i g := by
  intro h
  unfold purifyChainStageWire purifyChainLeafWire at h
  split at h
  · have htags := (purifyChainWireCode baseWires N M q).injective h
    cases htags
  · have htags := (purifyChainWireCode baseWires N M q).injective h
    simp at htags

/-- A chain gate does not read the continuation it produces. -/
theorem purifyChainStage_ne_next
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    purifyChainStageWire root i g.castSucc ≠
      purifyChainStageWire root i g.succ := by
  rw [purifyChainStageWire_succ]
  intro h
  unfold purifyChainStageWire at h
  split at h
  · have htags := (purifyChainWireCode baseWires N M q).injective h
    cases htags
  · rename_i hg
    change g.val ≠ 0 at hg
    have htags := (purifyChainWireCode baseWires N M q).injective h
    have hpair := Sum.inr.inj htags
    have hval : g.val - 1 = g.val :=
      congrArg (fun p : (Fin N × Fin M) × (Fin q × Bool) => p.2.1.val) hpair
    omega

/-- The two fresh outputs of one chain gate have different tags. -/
theorem purifyChainLeaf_ne_next
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    purifyChainLeafWire i g ≠
      purifyChainStageWire root i g.succ := by
  rw [purifyChainStageWire_succ]
  intro h
  have htags := (purifyChainWireCode baseWires N M q).injective h
  simp [purifyChainLeafWire] at htags

/-- Every added PURIFY gate has three distinct named ports. -/
theorem purifyChainGate_wellFormed
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (i : Fin N × Fin M) (g : Fin q) :
    (purifyChainGate (purifyChainStageWire root i)
      (purifyChainLeafWire i) g).WellFormed := by
  exact ⟨purifyChainStage_ne_leaf root i g,
    purifyChainStage_ne_next root i g,
    purifyChainLeaf_ne_next root i g⟩

/-- The actual extended array inherits local well-formedness from
its base and from the distinct chain tags. -/
theorem purifyChainRawCircuit_locallyWellFormed
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (hbase : ∀ g, (base.gate g).WellFormed)
    (root : Fin N × Fin M → Fin baseWires) :
    ∀ h, ((purifyChainRawCircuit (q := q) base root).gate h).WellFormed := by
  intro h
  obtain ⟨tag, rfl⟩ :=
    (purifyChainGateCode baseGates N M q).surjective h
  rcases tag with g | ⟨i, g⟩
  · simp only [purifyChainRawCircuit, Equiv.symm_apply_apply]
    apply PureGate.mapWires_wellFormed
      (fun u => purifyChainWireCode baseWires N M q (.inl u))
    · intro u v huv
      exact Sum.inl.inj
        ((purifyChainWireCode baseWires N M q).injective huv)
    · exact hbase g
  · rw [purifyChainRawCircuit_gate]
    exact purifyChainGate_wellFormed root i g

end FairDivision.FE.Hardness
