import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource

/-!
# Locality of three-valued Pure-Circuit gate satisfaction

A gate constraint reads only its named inputs and outputs. Changing
other wire values cannot affect whether it is satisfied. The feedback
transfer uses this to repair the unused companion values of the old
free-root cycles while keeping all purification, Boolean, and sorter
constraints satisfied.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Equality on a gate's finite input and output support preserves its
three-valued satisfaction relation. -/
theorem PureGate.isSatisfied_congr_support
    {n : ℕ}
    (gate : PureGate n)
    (x y : Fin n → PureValue)
    (hxy : ∀ v, v ∈ gate.inputs ∪ gate.outputs →
      x v = y v) :
    gate.IsSatisfied x ↔ gate.IsSatisfied y := by
  cases gate with
  | neg input output =>
      have hi : x input = y input := by
        apply hxy
        simp [PureGate.inputs]
      have ho : x output = y output := by
        apply hxy
        simp [PureGate.outputs]
      simp only [PureGate.IsSatisfied, hi, ho]
  | nor left right output =>
      have hl : x left = y left := by
        apply hxy
        simp [PureGate.inputs]
      have hr : x right = y right := by
        apply hxy
        simp [PureGate.inputs]
      have ho : x output = y output := by
        apply hxy
        simp [PureGate.outputs]
      simp only [PureGate.IsSatisfied, hl, hr, ho]
  | purify input output₁ output₂ =>
      have hi : x input = y input := by
        apply hxy
        simp [PureGate.inputs]
      have h₁ : x output₁ = y output₁ := by
        apply hxy
        simp [PureGate.outputs]
      have h₂ : x output₂ = y output₂ := by
        apply hxy
        simp [PureGate.outputs]
      simp only [PureGate.IsSatisfied, hi, h₁, h₂]

/-- A simpler support condition phrased as equality on every named
input and every named output. -/
theorem PureGate.isSatisfied_congr_ports
    {n : ℕ}
    (gate : PureGate n)
    (x y : Fin n → PureValue)
    (hin : ∀ v ∈ gate.inputs, x v = y v)
    (hout : ∀ v ∈ gate.outputs, x v = y v) :
    gate.IsSatisfied x ↔ gate.IsSatisfied y := by
  apply gate.isSatisfied_congr_support x y
  intro v hv
  rcases Finset.mem_union.mp hv with hi | ho
  · exact hin v hi
  · exact hout v ho

end FairDivision.FE.Hardness
