import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Mathlib.Tactic

/-!
# Exact numeric fields of every rewired raw fanout row

All gates read the dedicated leaf of their first ordered input port.
NOR also reads the dedicated leaf of its second ordered input port.
Outputs keep their old wire addresses, and unused NEG fields remain
canonical zero. The raw producer promise is precisely what makes the
copy lookup return each distinct physical input leaf.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

open StrongSpernerGateDescriptorRAM

variable {n gates : ℕ} (C : PureCircuit n gates)

def firstPortSlot (g : Fin gates) : C.InputSlot :=
  ⟨g, ⟨0, by cases C.gate g <;> simp [PureGate.inputArity]⟩⟩

def lastPortSlot (g : Fin gates) : C.InputSlot :=
  ⟨g, ⟨(C.gate g).inputArity - 1,
    by cases C.gate g <;> simp [PureGate.inputArity]⟩⟩

/-- The complete six-field record of the raw gate's closed-circuit
row, before physical serialization. -/
theorem closedRawGate_fields
    (hC : C.ProducerWellFormed) (g : Fin gates) :
    let raw := C.gate g
    let expanded := C.closedCircuit.gate (C.closedGateCode C.slotCode (.inl g))
    (tag0 expanded, tag1 expanded, arity expanded,
      firstAddress expanded, secondAddress expanded, thirdAddress expanded) =
      (tag0 raw, tag1 raw, arity raw,
        n + 2 * (C.slotCode (C.firstPortSlot g)).val,
        if tag1 raw = 1 then n + 2 * (C.slotCode (C.lastPortSlot g)).val
          else secondAddress raw,
        thirdAddress raw) := by
  dsimp
  rw [closedCircuit, C.taggedCircuit_raw_gate]
  cases hgate : C.gate g with
  | neg u out =>
      have hinput (raw : PureGate n) (hr : raw = .neg u out)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hcopy : C.copyTag g u = C.leafTag (C.firstPortSlot g) := by
        simpa [hinput (C.gate g) hgate, firstPortSlot] using
          C.copyTag_at_input hC g (C.firstPortSlot g).2
      simp [PureGate.rewireInputs, hcopy, tag0, tag1, arity,
        firstAddress, secondAddress, thirdAddress,
        C.closedWireCode_old_numeric, C.closedWireCode_leaf_numeric]
  | nor u v out =>
      have hinput (raw : PureGate n) (hr : raw = .nor u v out)
          (k : Fin raw.inputArity) : raw.inputAt k = if k.val = 0 then u else v := by
        subst raw
        rfl
      have hcopy0 : C.copyTag g u = C.leafTag (C.firstPortSlot g) := by
        simpa [hinput (C.gate g) hgate, firstPortSlot] using
          C.copyTag_at_input hC g (C.firstPortSlot g).2
      have hlast : (C.lastPortSlot g).2.val = 1 := by
        simp [lastPortSlot, hgate, PureGate.inputArity]
      have hcopy1 : C.copyTag g v = C.leafTag (C.lastPortSlot g) := by
        have hport := hinput (C.gate g) hgate (C.lastPortSlot g).2
        have hportv : (C.gate g).inputAt (C.lastPortSlot g).2 = v := by
          simpa only [hlast, if_neg (by decide : ¬ (1 : ℕ) = 0)] using hport
        exact (congrArg (C.copyTag g) hportv).symm.trans
          (C.copyTag_at_input hC g (C.lastPortSlot g).2)
      simp [PureGate.rewireInputs, hcopy0, hcopy1, tag0, tag1, arity,
        firstAddress, secondAddress, thirdAddress,
        C.closedWireCode_old_numeric, C.closedWireCode_leaf_numeric]
  | purify u out0 out1 =>
      have hinput (raw : PureGate n) (hr : raw = .purify u out0 out1)
          (k : Fin raw.inputArity) : raw.inputAt k = u := by
        subst raw
        rfl
      have hcopy : C.copyTag g u = C.leafTag (C.firstPortSlot g) := by
        simpa [hinput (C.gate g) hgate, firstPortSlot] using
          C.copyTag_at_input hC g (C.firstPortSlot g).2
      simp [PureGate.rewireInputs, hcopy, tag0, tag1, arity,
        firstAddress, secondAddress, thirdAddress,
        C.closedWireCode_old_numeric, C.closedWireCode_leaf_numeric]

end PureCircuit
end FairDivision.FE.Hardness
