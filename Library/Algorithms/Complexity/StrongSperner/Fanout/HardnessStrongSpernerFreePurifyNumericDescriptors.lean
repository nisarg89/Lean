import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitFreePurifyAssembly
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyCopyWireNumeric
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# Numeric descriptor targets for the physical free-root and PURIFY prefix

The first gate prefix of the StrongSperner paper circuit consists of an
eleven-gate constant gadget, two NOT gates per unary input, and one
PURIFY chain per unary input. These lemmas identify the exact finite
gate entries and their flattened numeric addresses. The physical writer
can use the numeric formulas without evaluating a typed `PureCircuit`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFreePurifyNumericDescriptors

open StrongSpernerGateDescriptorRAM
open StrongSpernerPurifyCopyWireNumeric

def rootCycleGateIndex {N M : ℕ}
    (i : Fin N × Fin M) (side : Bool) :
    Fin ((11 + (N * M) * 2) + (N * M) * 0) :=
  purifyChainGateCode (11 + (N * M) * 2) N M 0
    (.inl (freeRootGateCode N M (.inr (i, side))))

/-- The two root-cycle gates occupy consecutive positions after the
constant gadget. -/
theorem freeRootGateCode_cycle_numeric
    {N M : ℕ} (i : Fin N × Fin M) (side : Bool) :
    (freeRootGateCode N M (.inr (i, side))).val =
      11 + 2 * (finProdFinEquiv i).val +
        (if side then 1 else 0) := by
  cases side <;>
    simp [freeRootGateCode, finSumFinEquiv_apply_right,
      Fin.val_natAdd, finTwoEquiv,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.mul_comm]

/-- The companion occupies the high port of the same two-wire cycle. -/
theorem freeUnaryRootCompanion_numeric
    {N M : ℕ} (i : Fin N × Fin M) :
    (freeUnaryRootCompanion i).val =
      12 + 2 * (finProdFinEquiv i).val + 1 := by
  simp [freeUnaryRootCompanion, freeRootWireCode,
    finSumFinEquiv_apply_right, Fin.val_natAdd,
    finTwoEquiv, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- The first root-cycle record is the reverse NOT edge. -/
theorem freePurify_root_first_gate
    {N M q : ℕ} (i : Fin N × Fin M) :
    (freePurifyCircuit N M q).gate
      (purifyChainGateCode (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (i, false))))) =
      .neg
        (purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl (freeUnaryRootCompanion i)))
        (purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl (freeUnaryRoot i))) := by
  rw [freePurifyCircuit, purifyChainRawCircuit_base_gate,
    freeRootBaseCircuit_root_gate]
  rfl

/-- The second root-cycle record is the forward NOT edge. -/
theorem freePurify_root_second_gate
    {N M q : ℕ} (i : Fin N × Fin M) :
    (freePurifyCircuit N M q).gate
      (purifyChainGateCode (11 + (N * M) * 2) N M q
        (.inl (freeRootGateCode N M (.inr (i, true))))) =
      .neg
        (purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl (freeUnaryRoot i)))
        (purifyChainWireCode (12 + (N * M) * 2) N M q
          (.inl (freeUnaryRootCompanion i))) := by
  rw [freePurifyCircuit, purifyChainRawCircuit_base_gate,
    freeRootBaseCircuit_companion_gate]
  rfl

/-- The old-wire injection into a PURIFY extension preserves the
numeric address. -/
theorem purifyChainWireCode_old_numeric
    (baseWires N M q : ℕ) (u : Fin baseWires) :
    (purifyChainWireCode baseWires N M q (.inl u)).val = u.val := by
  simp [purifyChainWireCode, finSumFinEquiv_apply_left]

theorem freePurify_root_first_fields
    {N M q : ℕ} (i : Fin N × Fin M) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (i, false))))
    tag0 (G.gate j) = 0 ∧
      tag1 (G.gate j) = 0 ∧
      arity (G.gate j) = 2 ∧
      firstAddress (G.gate j) =
        12 + 2 * (finProdFinEquiv i).val + 1 ∧
      secondAddress (G.gate j) =
        12 + 2 * (finProdFinEquiv i).val ∧
      thirdAddress (G.gate j) = 0 := by
  dsimp
  rw [freePurify_root_first_gate]
  simp [tag0, tag1, arity, firstAddress,
    secondAddress, thirdAddress,
    purifyChainWireCode_old_numeric,
    freeUnaryRootCompanion_numeric,
    freeUnaryRoot_numeric]

theorem freePurify_root_second_fields
    {N M q : ℕ} (i : Fin N × Fin M) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode (11 + (N * M) * 2) N M q
      (.inl (freeRootGateCode N M (.inr (i, true))))
    tag0 (G.gate j) = 0 ∧
      tag1 (G.gate j) = 0 ∧
      arity (G.gate j) = 2 ∧
      firstAddress (G.gate j) =
        12 + 2 * (finProdFinEquiv i).val ∧
      secondAddress (G.gate j) =
        12 + 2 * (finProdFinEquiv i).val + 1 ∧
      thirdAddress (G.gate j) = 0 := by
  dsimp
  rw [freePurify_root_second_gate]
  simp [tag0, tag1, arity, firstAddress,
    secondAddress, thirdAddress,
    purifyChainWireCode_old_numeric,
    freeUnaryRootCompanion_numeric,
    freeUnaryRoot_numeric]

/-- The PURIFY chain occupies the final product-indexed gate block. -/
theorem purifyChainGateCode_numeric
    (N M q : ℕ) (i : Fin N × Fin M) (t : Fin q) :
    (purifyChainGateCode (11 + (N * M) * 2) N M q
      (.inr (i, t))).val =
      (11 + (N * M) * 2) +
        q * (finProdFinEquiv i).val + t.val := by
  simp [purifyChainGateCode,
    finSumFinEquiv_apply_right, Fin.val_natAdd,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- The previous high port feeds a positive PURIFY stage; stage zero
reads the root-cycle's low port. -/
def purifyStageInputAddress
    (N M q input stage : ℕ) : ℕ :=
  if stage = 0 then 12 + 2 * input
  else (12 + (N * M) * 2) +
    (q * 2) * input + 2 * (stage - 1) + 1

theorem purifyChainStageWire_numeric
    {N M q : ℕ} (i : Fin N × Fin M)
    (t : Fin q) :
    (purifyChainStageWire freeUnaryRoot i
      t.castSucc).val =
      purifyStageInputAddress N M q
        (finProdFinEquiv i).val t.val := by
  by_cases ht : t.val = 0
  · simp [purifyChainStageWire, ht,
      purifyStageInputAddress,
      purifyChainWireCode_old_numeric,
      freeUnaryRoot_numeric]
  · simp [purifyChainStageWire, ht,
      purifyStageInputAddress,
      purifyChainWireCode,
      purifyChainPortCode,
      finSumFinEquiv_apply_right,
      Fin.val_natAdd, finTwoEquiv,
      Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.mul_comm]

theorem purifyChainNextWire_numeric
    {N M q : ℕ} (i : Fin N × Fin M)
    (t : Fin q) :
    (purifyChainStageWire freeUnaryRoot i
      t.succ).val =
      (12 + (N * M) * 2) +
        (q * 2) * (finProdFinEquiv i).val +
        2 * t.val + 1 := by
  have hnonzero : (t.succ : Fin (q + 1)).val ≠ 0 := by
    simp
  simp [purifyChainStageWire, hnonzero,
    purifyChainWireCode,
    purifyChainPortCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd, finTwoEquiv,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

theorem freePurify_chain_fields
    {N M q : ℕ} (i : Fin N × Fin M)
    (t : Fin q) :
    let G := freePurifyCircuit N M q
    let j := purifyChainGateCode
      (11 + (N * M) * 2) N M q (.inr (i, t))
    tag0 (G.gate j) = 1 ∧
      tag1 (G.gate j) = 0 ∧
      arity (G.gate j) = 3 ∧
      firstAddress (G.gate j) =
        purifyStageInputAddress N M q
          (finProdFinEquiv i).val t.val ∧
      secondAddress (G.gate j) =
        (12 + (N * M) * 2) +
          (q * 2) * (finProdFinEquiv i).val +
          2 * t.val ∧
      thirdAddress (G.gate j) =
        (12 + (N * M) * 2) +
          (q * 2) * (finProdFinEquiv i).val +
          2 * t.val + 1 := by
  dsimp
  rw [freePurifyCircuit, purifyChainRawCircuit_gate]
  simp [purifyChainGate, tag0, tag1, arity,
    firstAddress, secondAddress, thirdAddress,
    purifyChainStageWire_numeric,
    purifyChainLeafWire_numeric,
    purifyChainNextWire_numeric]

end StrongSpernerFreePurifyNumericDescriptors
end FairDivision.FE.Hardness
