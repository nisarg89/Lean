import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitParallelSorterPorts
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitGateSupportMap
import Mathlib.Tactic

/-!
# Protected old wires stay private through all sorter gates

Every comparator reads two current sorter references and writes five
fresh outputs. If the initial references avoid a protected old wire,
all later references and all comparator gates avoid it too. The old
gate support remains embedded unchanged, so a two-gate privacy fact
passes through the full parallel sorter constructor.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A comparator block avoids a wire absent from its two inputs and
all five output slots. -/
theorem pureComparatorGate_avoids_wire
    {wires : ℕ}
    (left right reservedWire : Fin wires)
    (out : Fin 5 → Fin wires)
    (hleft : left ≠ reservedWire)
    (hright : right ≠ reservedWire)
    (hout : ∀ slot, out slot ≠ reservedWire)
    (slot : Fin 5) :
    reservedWire ∉
      (pureComparatorGate left right out slot).inputs ∪
        (pureComparatorGate left right out slot).outputs := by
  fin_cases slot <;>
    simp [pureComparatorGate, PureGate.inputs,
      PureGate.outputs, hleft.symm, hright.symm, fun z => (hout z).symm]

/-- Every block of a recursive comparator network avoids a protected
wire when every initial reference and generated output avoids it. -/
theorem comparatorNetworkConstruction_blocks_avoid
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset bound : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (reservedWire : Fin wires)
    (hbound : offset + steps.length ≤ bound)
    (hbefore : ∀ i, before i ≠ reservedWire)
    (hout : ∀ t, offset ≤ t → t < bound →
      ∀ slot, out t slot ≠ reservedWire) :
    ∀ block ∈
      (comparatorNetworkConstruction steps offset before out).1,
      ∀ slot,
        reservedWire ∉ (block slot).inputs ∪
          (block slot).outputs := by
  induction steps generalizing offset before with
  | nil =>
      intro block hblock
      simp [comparatorNetworkConstruction] at hblock
  | cons g gs ih =>
      simp only [List.length_cons] at hbound
      have hoff : offset < bound := by omega
      let next := comparatorWireUpdate g before (out offset)
      have hhead : ∀ slot,
          reservedWire ∉
            (pureComparatorGate
              (before g.low) (before g.high)
              (out offset) slot).inputs ∪
            (pureComparatorGate
              (before g.low) (before g.high)
              (out offset) slot).outputs := by
        intro slot
        exact pureComparatorGate_avoids_wire
          (before g.low) (before g.high) reservedWire
          (out offset) (hbefore g.low) (hbefore g.high)
          (hout offset (le_refl _) hoff) slot
      have hnext : ∀ i, next i ≠ reservedWire := by
        intro i
        by_cases hlow : i = g.low
        · simpa [next, comparatorWireUpdate, hlow] using
            hout offset (le_refl _) hoff 2
        · by_cases hhigh : i = g.high
          · have different : g.high ≠ g.low := by simpa only [hhigh] using hlow
            simpa [next, comparatorWireUpdate, different,
              hlow, hhigh] using
              hout offset (le_refl _) hoff 4
          · simpa [next, comparatorWireUpdate, hlow, hhigh] using hbefore i
      intro block hblock slot
      have hmem :
          block = pureComparatorGate
              (before g.low) (before g.high) (out offset) ∨
            block ∈
              (comparatorNetworkConstruction gs
                (offset + 1) next out).1 := by
        simpa [comparatorNetworkConstruction, next] using hblock
      rcases hmem with hfirst | htail
      · subst block
        exact hhead slot
      · exact ih (offset + 1) next (by omega)
          hnext (by
            intro t ht htb s
            exact hout t (by omega) htb s)
          block htail slot

/-- The finite comparator-network circuit inherits the block-list
avoidance property. -/
theorem comparatorNetworkCircuit_avoids_wire
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (bound : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (reservedWire : Fin wires)
    (hbound : steps.length ≤ bound)
    (hbefore : ∀ i, before i ≠ reservedWire)
    (hout : ∀ t, t < bound →
      ∀ slot, out t slot ≠ reservedWire) :
    ∀ g,
      reservedWire ∉
        ((comparatorNetworkCircuit steps before out).gate g).inputs ∪
        ((comparatorNetworkCircuit steps before out).gate g).outputs := by
  intro g
  let pair : Fin steps.length × Fin 5 :=
    finProdFinEquiv.symm g
  have hgate := comparatorNetworkCircuit_gate
    steps before out pair.1 pair.2
  have hblocks := comparatorNetworkConstruction_blocks_avoid
    steps 0 bound before out reservedWire
    (by simpa using hbound) hbefore
    (by intro t _ ht slot; exact hout t ht slot)
  have hmem :
      (comparatorNetworkConstruction steps 0 before out).1.get
        ⟨pair.1.val, by
          simpa [comparatorNetworkConstruction_length] using
            pair.1.isLt⟩ ∈
      (comparatorNetworkConstruction steps 0 before out).1 :=
    List.get_mem _ _
  have hblock := hblocks _ hmem pair.2
  have hg : finProdFinEquiv (pair.1, pair.2) = g := finProdFinEquiv.apply_symm_apply g
  rw [hg] at hgate
  simpa only [hgate] using hblock

/-- A tagged fresh comparator gate never names a protected old wire
when its coordinate's initial label wires avoid that wire. -/
theorem parallelSorterRawCircuit_new_gate_avoids_old
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    (reservedWire : Fin oldWires)
    (hlabel : ∀ coordinate copy,
      labelWire coordinate copy ≠ reservedWire)
    (coordinate : Fin N)
    (step : Fin (paperSorterSteps K))
    (slot : Fin 5) :
    parallelSorterOldWire reservedWire ∉
      ((parallelSorterRawCircuit hOld base labelWire).gate
        (parallelSorterGateCode oldGates N K
          (.inr ((coordinate, step), slot)))).inputs ∪
      ((parallelSorterRawCircuit hOld base labelWire).gate
        (parallelSorterGateCode oldGates N K
          (.inr ((coordinate, step), slot)))).outputs := by
  rw [parallelSorterRawCircuit_sorter_gate]
  apply comparatorNetworkCircuit_avoids_wire
    (paperBitonicSteps K) (paperSorterSteps K)
    (parallelSorterBefore labelWire coordinate)
    (parallelSorterOutputWire hOld coordinate)
    (parallelSorterOldWire reservedWire)
    (by rfl)
  · intro copy heq
    apply hlabel coordinate copy
    have htag := (parallelSorterWireCode oldWires N K).injective heq
    exact Sum.inl.inj htag
  · intro t ht slot
    simp only [parallelSorterOutputWire, dif_pos ht]
    exact parallelSorterFreshWire_ne_old coordinate
      ⟨t, ht⟩ slot reservedWire

/-- The parallel sorter preserves any two-gate privacy property of
its old circuit. -/
theorem parallelSorterRawCircuit_companion_private
    {oldWires oldGates N K : ℕ}
    (hOld : 0 < oldWires)
    (base : PureCircuit oldWires oldGates)
    (labelWire : Fin N → Fin K → Fin oldWires)
    {α : Type*}
    (companion : α → Fin oldWires)
    (rootGate companionGate : α → Fin oldGates)
    (hbase : ∀ i g,
      companion i ∈ (base.gate g).inputs ∪
        (base.gate g).outputs →
      g = rootGate i ∨ g = companionGate i)
    (hlabel : ∀ i coordinate copy,
      labelWire coordinate copy ≠ companion i)
    (i : α)
    (g : Fin (oldGates +
      (N * paperSorterSteps K) * 5))
    (hmem : parallelSorterOldWire (companion i) ∈
      ((parallelSorterRawCircuit hOld base labelWire).gate g).inputs ∪
      ((parallelSorterRawCircuit hOld base labelWire).gate g).outputs) :
    g = parallelSorterGateCode oldGates N K
        (.inl (rootGate i)) ∨
      g = parallelSorterGateCode oldGates N K
        (.inl (companionGate i)) := by
  let gateCode := parallelSorterGateCode oldGates N K
  rcases htag : gateCode.symm g with old |
    ⟨⟨coordinate, step⟩, slot⟩
  · have hg : g = gateCode (.inl old) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    rw [parallelSorterRawCircuit_base_gate] at hmem
    have hOld : companion i ∈
        (base.gate old).inputs ∪
        (base.gate old).outputs := by
      apply (PureGate.mem_mapWires_support_iff
        parallelSorterOldWire
        (by
          intro a b hab
          have h := (parallelSorterWireCode oldWires N K).injective hab
          exact Sum.inl.inj h)
        (base.gate old) (companion i)).1
      exact hmem
    rcases hbase i old hOld with hroot | hcomp
    · exact Or.inl (by simp [hroot, gateCode])
    · exact Or.inr (by simp [hcomp, gateCode])
  · have hg : g = gateCode
        (.inr ((coordinate, step), slot)) := by
      simpa [htag] using
        (gateCode.apply_symm_apply g).symm
    subst g
    exact False.elim
      (parallelSorterRawCircuit_new_gate_avoids_old
        hOld base labelWire (companion i)
        (fun coordinate copy => hlabel i coordinate copy)
        coordinate step slot hmem)

end FairDivision.FE.Hardness
