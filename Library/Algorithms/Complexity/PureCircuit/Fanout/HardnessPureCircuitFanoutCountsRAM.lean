import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutClosedStoreRAM
import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutNumericTags
import Mathlib.Tactic

/-!
# Physical closed-circuit counts and sink/cycle bases

The actual occurrence enumeration supplies `fanout.slot.count`.
This fixed scalar program computes all subsequent row and wire bases,
initializes the sink accumulator, and prepares the exact final
serializer wire/gate counts.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuitFanoutCountsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def setupClosedCounts : Com :=
  .seq (.assign "fanout.slots.twice" (.mul (.lit 2) (.var "fanout.slot.count")))
    (.seq (.assign "fanout.sink.wireBase"
        (.add (.var "fanout.raw.wires") (.var "fanout.slots.twice")))
      (.seq (.assign "fanout.sink.gateBase"
          (.add (.var "fanout.raw.gates") (.var "fanout.slot.count")))
        (.seq (.assign "fanout.cycle.wireBase"
            (.add (.var "fanout.raw.wires") (.var "fanout.sink.wireBase")))
          (.seq (.assign "fanout.cycle.gateBase"
              (.add (.var "fanout.sink.gateBase") (.var "fanout.raw.wires")))
            (.seq (.assign "source.wires" (.add (.var "fanout.cycle.wireBase") (.lit 2)))
              (.seq (.assign "source.gates" (.add (.var "fanout.cycle.gateBase") (.lit 2)))
                (.seq (.assign "source.gate.count" (.var "source.gates"))
                  (.assign "fanout.sink.accumulator"
                    (.add (.var "fanout.cycle.wireBase") (.lit 1))))))))))

theorem setupClosedCounts_spec
    (B n gates t : ℕ) (hB : 3 < B)
    (hWire : 2 * n + 2 * t + 2 < B)
    (hGate : gates + t + n + 2 < B) :
    Spec B
      (fun σ => σ.vars "fanout.raw.wires" = n ∧
        σ.vars "fanout.raw.gates" = gates ∧
        σ.vars "fanout.slot.count" = t)
      setupClosedCounts
      (fun σ τ =>
        τ.vars "fanout.sink.wireBase" = n + 2 * t ∧
        τ.vars "fanout.sink.gateBase" = gates + t ∧
        τ.vars "fanout.cycle.wireBase" = 2 * n + 2 * t ∧
        τ.vars "fanout.cycle.gateBase" = gates + t + n ∧
        τ.vars "fanout.sink.accumulator" = 2 * n + 2 * t + 1 ∧
        τ.vars "source.wires" = 2 * n + 2 * t + 2 ∧
        τ.vars "source.gates" = gates + t + n + 2 ∧
        τ.vars "source.gate.count" = gates + t + n + 2 ∧
        τ.vars "fanout.raw.wires" = n ∧
        τ.vars "fanout.raw.gates" = gates ∧
        τ.vars "fanout.slot.count" = t ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      34 := by
  intro σ ⟨hn, hg, ht⟩
  dsimp [setupClosedCounts]
  run_vcg
  all_goals simp_all <;> omega

end PureCircuitFanoutCountsRAM
end FairDivision.FE.Hardness
