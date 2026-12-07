import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutRawGateFields
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutInputPortPrefix
import Mathlib.Tactic

/-!
# Physical rewriting of loaded raw-gate input registers

The raw descriptor loader supplies the original gate fields.  This
fixed command reads the gate's first dedicated slot and replaces its
first input by that slot's leaf address. NOR reads and replaces its
second input as well. NEG's unused third field is normalized to zero.
Outputs and gate tags retain their original values.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutRawPrepareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open StrongSpernerGateWordWriterRAM

def prepareLoadedRawInputs : Com :=
  .seq (.assign "fanout.raw.firstSlot"
      (.get "fanout.firstSlot" (.var "source.gate.i")))
    (.seq (.assign "gate.u"
        (.add (.var "fanout.raw.wires")
          (.mul (.lit 2) (.var "fanout.raw.firstSlot"))))
      (.seq
        (.ite (.eq (.var "gate.bit1") (.lit 1))
          (.seq (.assign "fanout.raw.secondSlot"
              (.get "fanout.secondSlot" (.var "source.gate.i")))
            (.assign "gate.v"
              (.add (.var "fanout.raw.wires")
                (.mul (.lit 2) (.var "fanout.raw.secondSlot")))))
          .skip)
        (.ite (.eq (.var "gate.arity") (.lit 2))
          (.assign "gate.w" (.lit 0)) .skip)))

/-- All raw-row field changes are physically computed from the two
slot maps produced by the occurrence enumerator. -/
theorem prepareLoadedRawInputs_spec
    {n gates B : ℕ} (gate : PureGate n) (g : Fin gates)
    (t first second : ℕ)
    (hB : 3 < B) (hG : gates < B)
    (hWire : 2 * n + 2 * t + 2 < B)
    (hFirst : first < t) (hSecond : second < t) :
    Spec B
      (fun σ => PreparedGate gate σ ∧
        σ.vars "source.gate.i" = g.val ∧
        σ.vars "fanout.raw.wires" = n ∧
        (σ.arrs "fanout.firstSlot").length = gates ∧
        (σ.arrs "fanout.secondSlot").length = gates ∧
        (σ.arrs "fanout.firstSlot").getD g.val 0 = first ∧
        (σ.arrs "fanout.secondSlot").getD g.val 0 = second)
      prepareLoadedRawInputs
      (fun σ τ =>
        τ.vars "source.gate.i" = g.val ∧
        τ.vars "gate.bit0" = tag0 gate ∧
        τ.vars "gate.bit1" = tag1 gate ∧
        τ.vars "gate.arity" = arity gate ∧
        τ.vars "gate.u" = n + 2 * first ∧
        τ.vars "gate.v" = (if tag1 gate = 1 then n + 2 * second else secondAddress gate) ∧
        τ.vars "gate.w" = thirdAddress gate ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      28 := by
  intro σ ⟨hGate, hIndex, hn, hFirstLength, hSecondLength, hFirstCell, hSecondCell⟩
  have hg := g.isLt
  have hFirstBound : g.val < (σ.arrs "fanout.firstSlot").length := by omega
  have hSecondBound : g.val < (σ.arrs "fanout.secondSlot").length := by omega
  rw [List.getD_eq_getElem _ _ hFirstBound] at hFirstCell
  rw [List.getD_eq_getElem _ _ hSecondBound] at hSecondCell
  cases gate with
  | neg u v =>
      rcases hGate with ⟨h0, h1, ha, hu, hv⟩
      have hU := u.isLt
      have hV := v.isLt
      dsimp [prepareLoadedRawInputs]
      run_vcg
      all_goals simp_all [tag0, tag1, arity, secondAddress, thirdAddress] <;> omega
  | nor u v w =>
      rcases hGate with ⟨h0, h1, ha, hu, hv, hw⟩
      have hU := u.isLt
      have hV := v.isLt
      have hW := w.isLt
      dsimp [prepareLoadedRawInputs]
      run_vcg
      all_goals simp_all [tag0, tag1, arity, secondAddress, thirdAddress] <;> omega
  | purify u v w =>
      rcases hGate with ⟨h0, h1, ha, hu, hv, hw⟩
      have hU := u.isLt
      have hV := v.isLt
      have hW := w.isLt
      dsimp [prepareLoadedRawInputs]
      run_vcg
      all_goals simp_all [tag0, tag1, arity, secondAddress, thirdAddress] <;> omega

end PureCircuitFanoutRawPrepareRAM
end FairDivision.FE.Hardness
