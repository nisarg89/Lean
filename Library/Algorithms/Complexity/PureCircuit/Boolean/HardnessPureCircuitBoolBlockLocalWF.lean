import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitBoolBlockArray
import Mathlib.Tactic

/-!
# Local well-formedness of every Boolean-simulation block gate

The two copied argument wires occupy different tagged positions. This
proves local Pure-Circuit well-formedness even for a Boolean gate with
identical source operands.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Under the natural disjointness conditions for a fresh block, every
one of its nine gates has distinct named ports. -/
theorem boolGateBlock_wellFormed
    {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (hout : Function.Injective out)
    (hinput : ∀ j slot, input j ≠ out slot)
    (hprevious : ∀ j, boolGateReads gate j →
      ∀ slot, previous j ≠ out slot)
    (hzero : ∀ slot, zero ≠ out slot)
    (hone : ∀ slot, one ≠ out slot) :
    ∀ slot : Fin 9,
      (boolGateBlock gate input previous zero one out slot).WellFormed := by
  have hdistinct : ∀ s t : Fin 9, s ≠ t → out s ≠ out t := by
    intro s t hst
    exact fun h => hst (hout h)
  cases gate with
  | input j =>
      intro slot
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hinput, hdistinct]
  | constant b =>
      intro slot
      cases b <;> fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hzero, hone, hdistinct]
  | negate j =>
      have hj : ∀ slot, previous j ≠ out slot :=
        hprevious j (by simp [boolGateReads])
      intro slot
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hj, hdistinct]
  | conj j k =>
      have hj : ∀ slot, previous j ≠ out slot :=
        hprevious j (by simp [boolGateReads])
      have hk : ∀ slot, previous k ≠ out slot :=
        hprevious k (by simp [boolGateReads])
      intro slot
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hj, hk, hdistinct]
  | disj j k =>
      have hj : ∀ slot, previous j ≠ out slot :=
        hprevious j (by simp [boolGateReads])
      have hk : ∀ slot, previous k ≠ out slot :=
        hprevious k (by simp [boolGateReads])
      intro slot
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hj, hk, hdistinct]
  | exclusiveOr j k =>
      have hj : ∀ slot, previous j ≠ out slot :=
        hprevious j (by simp [boolGateReads])
      have hk : ∀ slot, previous k ≠ out slot :=
        hprevious k (by simp [boolGateReads])
      intro slot
      fin_cases slot <;>
        simp [boolGateBlock, PureGate.WellFormed,
          hj, hk, hdistinct]

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- Each of the nine block gates produces exactly its own fresh wire. -/
theorem boolGateBlock_outputs
    {inputs gates wires : ℕ}
    (gate : FairDivision.FE.BoolGate inputs gates)
    (input : Fin inputs → Fin wires)
    (previous : Fin gates → Fin wires)
    (zero one : Fin wires)
    (out : Fin 9 → Fin wires)
    (slot : Fin 9) :
    (boolGateBlock gate input previous zero one out slot).outputs =
      {out slot} := by
  cases gate <;> fin_cases slot <;>
    simp [boolGateBlock, PureGate.outputs]

/-- Injective wire renaming transports local gate well-formedness. -/
theorem PureGate.mapWires_wellFormed
    {n m : ℕ}
    (f : Fin n → Fin m)
    (hf : Function.Injective f)
    (gate : PureGate n)
    (hgate : gate.WellFormed) :
    (gate.mapWires f).WellFormed := by
  cases gate with
  | neg u v =>
      exact fun h => hgate (hf h)
  | nor u v w =>
      exact ⟨fun h => hgate.1 (hf h),
        fun h => hgate.2.1 (hf h),
        fun h => hgate.2.2 (hf h)⟩
  | purify u v w =>
      exact ⟨fun h => hgate.1 (hf h),
        fun h => hgate.2.1 (hf h),
        fun h => hgate.2.2 (hf h)⟩

end FairDivision.FE.Hardness
