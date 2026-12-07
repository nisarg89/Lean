import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitWireFieldRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec

/-!
# Physical gate-field reader

Two bounded wire indices are mandatory in every Pure-Circuit gate
record. NOR and PURIFY have one additional index. These fixed
compositions preserve earlier gate-field registers while consuming the
later framed fields.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateFieldsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM CircuitWireFieldRAM

/-- Cost of one public length-prefixed natural field and copy. -/
def wireFieldCost (k : ℕ) : ℕ :=
  ((9 * (Nat.size k + 1) + 8) +
    (25 * Nat.size k + 22) + 2 + 4) + 2

def readTwoWireFields : Com :=
  .seq (readWireField "gate.u")
    (readWireField "gate.v")

def readThreeWireFields : Com :=
  .seq readTwoWireFields
    (readWireField "gate.w")

/-- Exact two-field read, preserving the next gate-record suffix. -/
theorem readTwoWireFields_spec
    {n B : ℕ} (u v : Fin n) (tail : List ℕ)
    (huBinary : 2 ^ (Nat.size u.val + 1) < B)
    (hvBinary : 2 ^ (Nat.size v.val + 1) < B)
    (huSquare : u.val * u.val + u.val + 1 < B)
    (hvSquare : v.val * v.val + v.val + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp =
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++ tail)
      readTwoWireFields
      (fun σ τ =>
        τ.vars "gate.u" = u.val ∧
        τ.vars "gate.v" = v.val ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (wireFieldCost u.val + wireFieldCost v.val) := by
  intro σ hin
  obtain ⟨υ, hrU, hu, hinυ, houtυ⟩ :=
    (readWireField_spec "gate.u" u.val B
      (bitWords (pureWireIndexBits v) ++ tail)
      huBinary huSquare) σ (by
        simpa [pureWireIndexBits, List.append_assoc]
          using hin)
  obtain ⟨τ, hrV, hv, hinτ, houtτ⟩ :=
    (readWireField_spec "gate.v" v.val B tail
      hvBinary hvSquare) υ (by
        simpa [pureWireIndexBits] using hinυ)
  refine ⟨τ, ?_, ?_, hv, hinτ, ?_⟩
  · simpa [readTwoWireFields, wireFieldCost]
      using hrU.seq hrV
  · rw [hrV.frame_var "gate.u" (by decide)]
    exact hu
  · exact houtτ.trans houtυ

/-- Exact three-field read, with both preceding wire registers framed. -/
theorem readThreeWireFields_spec
    {n B : ℕ} (u v w : Fin n) (tail : List ℕ)
    (huBinary : 2 ^ (Nat.size u.val + 1) < B)
    (hvBinary : 2 ^ (Nat.size v.val + 1) < B)
    (hwBinary : 2 ^ (Nat.size w.val + 1) < B)
    (huSquare : u.val * u.val + u.val + 1 < B)
    (hvSquare : v.val * v.val + v.val + 1 < B)
    (hwSquare : w.val * w.val + w.val + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp =
          bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++ tail)
      readThreeWireFields
      (fun σ τ =>
        τ.vars "gate.u" = u.val ∧
        τ.vars "gate.v" = v.val ∧
        τ.vars "gate.w" = w.val ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (wireFieldCost u.val + wireFieldCost v.val +
        wireFieldCost w.val) := by
  intro σ hin
  obtain ⟨υ, hrUV, hu, hv, hinυ, houtυ⟩ :=
    (readTwoWireFields_spec u v
      (bitWords (pureWireIndexBits w) ++ tail)
      huBinary hvBinary huSquare hvSquare)
      σ (by simpa [List.append_assoc] using hin)
  obtain ⟨τ, hrW, hw, hinτ, houtτ⟩ :=
    (readWireField_spec "gate.w" w.val B tail
      hwBinary hwSquare) υ (by
        simpa [pureWireIndexBits] using hinυ)
  refine ⟨τ, ?_, ?_, ?_, hw, hinτ, ?_⟩
  · simpa [readThreeWireFields, wireFieldCost,
      Nat.add_assoc] using hrUV.seq hrW
  · rw [hrW.frame_var "gate.u" (by decide)]
    exact hu
  · rw [hrW.frame_var "gate.v" (by decide)]
    exact hv
  · exact houtτ.trans houtυ

end CircuitGateFieldsRAM
end FairDivision.FE.Hardness
