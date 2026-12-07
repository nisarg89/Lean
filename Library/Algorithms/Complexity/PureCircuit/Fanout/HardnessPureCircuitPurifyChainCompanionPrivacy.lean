import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitPurifyChainArrayProducer
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitGateSupportMap

/-!
# Companion privacy through all PURIFY chains

An embedded old companion wire is disjoint from every fresh PURIFY
output. The only old input read by a chain is its named root, which is
distinct from every companion. Therefore extending the free-root base
by all chains preserves the exact two-gate privacy property.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every named chain stage is distinct from an embedded old wire `w`
when all roots are distinct from `w`. -/
theorem purifyChainStageWire_ne_old
    {baseWires N M q : ℕ}
    (root : Fin N × Fin M → Fin baseWires)
    (w : Fin baseWires)
    (hroot : ∀ i, root i ≠ w)
    (i : Fin N × Fin M) (t : Fin (q + 1)) :
    purifyChainStageWire root i t ≠
      purifyChainWireCode baseWires N M q (.inl w) := by
  intro h
  by_cases ht : t.val = 0
  · simp only [purifyChainStageWire, dif_pos ht] at h
    have htag := (purifyChainWireCode baseWires N M q).injective h
    exact hroot i (Sum.inl.inj htag)
  · simp only [purifyChainStageWire, dif_neg ht] at h
    have htag := (purifyChainWireCode baseWires N M q).injective h
    cases htag

/-- A fresh PURIFY leaf is distinct from every old wire. -/
theorem purifyChainLeafWire_ne_old
    {baseWires N M q : ℕ}
    (i : Fin N × Fin M) (g : Fin q)
    (w : Fin baseWires) :
    purifyChainLeafWire i g ≠
      purifyChainWireCode baseWires N M q (.inl w) := by
  intro h
  have htag := (purifyChainWireCode baseWires N M q).injective h
  cases htag

/-- No new PURIFY gate names any embedded old companion wire. -/
theorem purifyChainRawCircuit_new_gate_avoids_companion
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root companion : Fin N × Fin M → Fin baseWires)
    (hdisjoint : ∀ i j, root i ≠ companion j)
    (i : Fin N × Fin M) (g : Fin q)
    (j : Fin N × Fin M) :
    purifyChainWireCode baseWires N M q
      (.inl (companion j)) ∉
      ((purifyChainRawCircuit base root).gate
        (purifyChainGateCode baseGates N M q
          (.inr (i, g)))).inputs ∪
      ((purifyChainRawCircuit base root).gate
        (purifyChainGateCode baseGates N M q
          (.inr (i, g)))).outputs := by
  rw [purifyChainRawCircuit_gate]
  intro hmem
  have hports :
      purifyChainWireCode baseWires N M q
        (.inl (companion j)) =
          purifyChainStageWire root i g.castSucc ∨
      purifyChainWireCode baseWires N M q
        (.inl (companion j)) = purifyChainLeafWire i g ∨
      purifyChainWireCode baseWires N M q
        (.inl (companion j)) =
          purifyChainStageWire root i g.succ := by
    simpa [purifyChainGate, PureGate.inputs,
      PureGate.outputs, or_left_comm] using hmem
  rcases hports with hstage | hleaf | hnext
  · exact purifyChainStageWire_ne_old root
      (companion j) (fun k => hdisjoint k j)
      i g.castSucc hstage.symm
  · exact purifyChainLeafWire_ne_old i g
      (companion j) hleaf.symm
  · exact purifyChainStageWire_ne_old root
      (companion j) (fun k => hdisjoint k j)
      i g.succ hnext.symm

/-- Any two-gate companion privacy property of the base circuit is
preserved under the finite PURIFY-chain constructor. -/
theorem purifyChainRawCircuit_companion_private
    {baseWires baseGates N M q : ℕ}
    (base : PureCircuit baseWires baseGates)
    (root companion : Fin N × Fin M → Fin baseWires)
    (rootGate companionGate : Fin N × Fin M → Fin baseGates)
    (hdisjoint : ∀ i j, root i ≠ companion j)
    (hbase : ∀ i g,
      companion i ∈ (base.gate g).inputs ∪
        (base.gate g).outputs →
      g = rootGate i ∨ g = companionGate i)
    (i : Fin N × Fin M)
    (g : Fin (baseGates + (N * M) * q))
    (hmem : purifyChainWireCode baseWires N M q
        (.inl (companion i)) ∈
      ((purifyChainRawCircuit base root).gate g).inputs ∪
        ((purifyChainRawCircuit base root).gate g).outputs) :
    g = purifyChainGateCode baseGates N M q
        (.inl (rootGate i)) ∨
      g = purifyChainGateCode baseGates N M q
        (.inl (companionGate i)) := by
  let gateCode := purifyChainGateCode baseGates N M q
  rcases htag : gateCode.symm g with old | ⟨j, step⟩
  · have hg : g = gateCode (.inl old) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [purifyChainRawCircuit_base_gate] at hmem
    have hOld : companion i ∈
        (base.gate old).inputs ∪ (base.gate old).outputs := by
      apply (PureGate.mem_mapWires_support_iff
        (fun u => purifyChainWireCode baseWires N M q (.inl u))
        (by
          intro a b hab
          have h := (purifyChainWireCode baseWires N M q).injective hab
          exact Sum.inl.inj h)
        (base.gate old) (companion i)).1
      exact hmem
    rcases hbase i old hOld with hroot | hcomp
    · exact Or.inl (by simp [hroot, gateCode])
    · exact Or.inr (by simp [hcomp, gateCode])
  · have hg : g = gateCode (.inr (j, step)) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    exact False.elim
      (purifyChainRawCircuit_new_gate_avoids_companion
        base root companion hdisjoint j step i hmem)

end FairDivision.FE.Hardness
