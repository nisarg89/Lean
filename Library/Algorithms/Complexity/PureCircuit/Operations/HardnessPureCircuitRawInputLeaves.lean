import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitTaggedArray

/-!
# Actual raw-gate inputs are dedicated occurrence leaves

The total copy map defaults to a terminal sink for unused arguments, but
a raw gate reads only its actual input ports. Each such port receives its
own fresh occurrence leaf. This distinguishes the raw-gate consumers from
the NOR consumer of every fanout terminal.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- Every input read by a rewired raw gate is an occurrence leaf, never a
default terminal used only to make the copy map total. -/
theorem taggedCircuit_raw_input_is_leaf
    (hC : C.ProducerWellFormed)
    (wireCode : C.ClosedWireTag ≃ Fin C.fanoutClosedWireCount)
    (gateCode : C.ClosedGateTag ≃ Fin C.fanoutClosedGateCount)
    (g : Fin gates) (w : Fin C.fanoutClosedWireCount)
    (hw : w ∈ ((C.taggedCircuit wireCode gateCode).gate
      (gateCode (.inl g))).inputs) :
    ∃ slot : C.InputSlot, w = wireCode (C.leafTag slot) := by
  rw [C.taggedCircuit_raw_gate wireCode gateCode g] at hw
  cases hgate : C.gate g with
  | neg u out =>
      have hinput (raw : PureGate n) (hr : raw = .neg u out)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      let i : Fin (C.gate g).inputArity :=
        ⟨0, by simp [hgate, PureGate.inputArity]⟩
      have hcopy : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
        simpa [hinput (C.gate g) hgate, i] using
          C.copyTag_at_input hC g i
      have hwire : w = wireCode (C.copyTag g u) := by
        simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
      exact ⟨⟨g, i⟩, hwire.trans (congrArg wireCode hcopy)⟩
  | nor u v out =>
      have hinput (raw : PureGate n) (hr : raw = .nor u v out)
          (k : Fin raw.inputArity) : raw.inputAt k = if k.val = 0 then u else v := by
        subst raw
        rfl
      let i₀ : Fin (C.gate g).inputArity :=
        ⟨0, by simp [hgate, PureGate.inputArity]⟩
      let i₁ : Fin (C.gate g).inputArity :=
        ⟨1, by simp [hgate, PureGate.inputArity]⟩
      have hcopy₀ : C.copyTag g u = C.leafTag ⟨g, i₀⟩ := by
        simpa [hinput (C.gate g) hgate, i₀] using
          C.copyTag_at_input hC g i₀
      have hcopy₁ : C.copyTag g v = C.leafTag ⟨g, i₁⟩ := by
        simpa [hinput (C.gate g) hgate, i₁] using
          C.copyTag_at_input hC g i₁
      have hwire : w = wireCode (C.copyTag g u) ∨
          w = wireCode (C.copyTag g v) := by
        simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
      rcases hwire with hleft | hright
      · exact ⟨⟨g, i₀⟩, hleft.trans (congrArg wireCode hcopy₀)⟩
      · exact ⟨⟨g, i₁⟩, hright.trans (congrArg wireCode hcopy₁)⟩
  | purify u out₀ out₁ =>
      have hinput (raw : PureGate n) (hr : raw = .purify u out₀ out₁)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      let i : Fin (C.gate g).inputArity :=
        ⟨0, by simp [hgate, PureGate.inputArity]⟩
      have hcopy : C.copyTag g u = C.leafTag ⟨g, i⟩ := by
        simpa [hinput (C.gate g) hgate, i] using
          C.copyTag_at_input hC g i
      have hwire : w = wireCode (C.copyTag g u) := by
        simpa [hgate, PureGate.rewireInputs, PureGate.inputs] using hw
      exact ⟨⟨g, i⟩, hwire.trans (congrArg wireCode hcopy)⟩

end PureCircuit
end FairDivision.FE.Hardness
