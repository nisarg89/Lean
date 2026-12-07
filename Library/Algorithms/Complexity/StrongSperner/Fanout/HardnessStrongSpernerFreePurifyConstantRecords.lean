import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyNumericDescriptors
import Mathlib.Tactic

/-!
# Eleven literal records for the closed constant gadget

These are the actual six fields in the finite constant-base gate
array. The finite proof makes the static RAM table independent of
`N`, `M`, and the PURIFY chain length.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFreePurifyConstantRecords

open StrongSpernerGateDescriptorRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerFreePurifyNumericDescriptors

/-- The six numeric fields in public circuit-word order. -/
def constantRecord (g : Fin 11) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match g.val with
  | 0 => (0, 0, 2, 1, 0, 0)
  | 1 => (0, 0, 2, 0, 1, 0)
  | 2 => (1, 0, 3, 0, 2, 3)
  | 3 => (0, 0, 2, 2, 4, 0)
  | 4 => (0, 0, 2, 3, 5, 0)
  | 5 => (0, 1, 3, 2, 4, 6)
  | 6 => (0, 1, 3, 3, 5, 7)
  | 7 => (0, 0, 2, 6, 8, 0)
  | 8 => (0, 0, 2, 7, 9, 0)
  | 9 => (0, 1, 3, 8, 9, 10)
  | _ => (0, 0, 2, 10, 11, 0)

theorem constantRecord_eq_gate
    (g : Fin 11) :
    constantRecord g =
      (tag0 (constantBaseCircuit.gate g),
       tag1 (constantBaseCircuit.gate g),
       arity (constantBaseCircuit.gate g),
       firstAddress (constantBaseCircuit.gate g),
       secondAddress (constantBaseCircuit.gate g),
       thirdAddress (constantBaseCircuit.gate g)) := by
  fin_cases g <;>
    decide

/-- The constant-prefix ordinal remains unchanged in the enlarged
free-root and PURIFY gate codes. -/
theorem freePurify_constant_gate_index
    (N M q : ℕ) (g : Fin 11) :
    (purifyChainGateCode (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inl g)))).val =
        g.val := by
  simp [purifyChainGateCode, freeRootGateCode,
    finSumFinEquiv_apply_left]

/-- The constant records are literally the first eleven records of
the full physical prefix. -/
theorem freePurify_constant_record
    (N M q : ℕ) (g : Fin 11) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode
      (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inl g)))
    constantRecord g =
      (tag0 (G.gate j),
       tag1 (G.gate j),
       arity (G.gate j),
       firstAddress (G.gate j),
       secondAddress (G.gate j),
       thirdAddress (G.gate j)) := by
  dsimp
  rw [freePurifyCircuit,
    purifyChainRawCircuit_base_gate,
    freeRootBaseCircuit_constant_gate,
    constantRecord_eq_gate]
  cases hg : constantBaseCircuit.gate g <;>
    simp [PureGate.mapWires,
      tag0, tag1, arity,
      firstAddress, secondAddress, thirdAddress,
      purifyChainWireCode_old_numeric,
      freeRootWireCode, constantBaseCircuit,
      finSumFinEquiv_apply_left]

end StrongSpernerFreePurifyConstantRecords
end FairDivision.FE.Hardness
