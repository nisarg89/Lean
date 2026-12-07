import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordCanonicalNegRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordCanonicalThreeRAM
import Mathlib.Tactic

/-!
# One canonical guarded gate record, uniformly by kind

The three public tags have one common physical gate-register
postcondition. This is the parser interface for the fixed gadget edge
writer. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeGateRecordCanonicalNegRAM
open CircuitSafeGateRecordCanonicalThreeRAM
open CircuitSafeTwoWireCanonicalRAM
open CircuitCappedBinaryLoopRAM
open CircuitGateScheduleRAM
open LiteralBitEmitterRAM

/-- A coarse but explicit time allowance for one source record. -/
def safeGateRecordCost {n : ℕ} : PureGate n → ℕ
  | .neg u v =>
      60 + canonicalWireCost u.val +
        canonicalWireCost v.val + 140
  | .nor u v w =>
      60 + canonicalWireCost u.val +
        canonicalWireCost v.val +
          canonicalWireCost w.val + 340
  | .purify u v w =>
      60 + canonicalWireCost u.val +
        canonicalWireCost v.val +
          canonicalWireCost w.val + 340

/-- Genuine source records pass the total guarded parser and leave
the exact common gate-register invariant. -/
theorem readSafeGateRecord_canonical
    {n m B cap : ℕ} (g : Fin m)
    (gate : PureGate n) (tail : List ℕ)
    (hB : 3 < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hfit : ∀ k < n,
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat k))
    (hinputB :
      (bitWords (pureGateBits gate) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "gate.g" = g.val ∧
        σ.inp = bitWords (pureGateBits gate) ++
          tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureGateBits gate) ++
            tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeGateRecord
      (fun σ τ =>
        GateRegisters g gate τ ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (safeGateRecordCost gate) := by
  cases gate with
  | neg u v =>
      simpa [safeGateRecordCost] using
        readSafeGateRecord_neg g u v tail
          hB hnB hcapB
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hfit u.val u.isLt)
          (hfit v.val v.isLt)
          hinputB
  | nor u v w =>
      simpa [safeGateRecordCost] using
        readSafeGateRecord_nor g u v w tail
          hB hnB hcapB
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hBinary w.val w.isLt)
          (hfit u.val u.isLt)
          (hfit v.val v.isLt)
          (hfit w.val w.isLt)
          hinputB
  | purify u v w =>
      simpa [safeGateRecordCost] using
        readSafeGateRecord_purify g u v w tail
          hB hnB hcapB
          (hBinary u.val u.isLt)
          (hBinary v.val v.isLt)
          (hBinary w.val w.isLt)
          (hfit u.val u.isLt)
          (hfit v.val v.isLt)
          (hfit w.val w.isLt)
          hinputB

end CircuitSafeGateRecordCanonicalRAM
end FairDivision.FE.Hardness
