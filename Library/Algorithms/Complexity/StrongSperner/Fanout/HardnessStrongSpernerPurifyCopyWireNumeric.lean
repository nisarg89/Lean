import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyCopyWireOrder
import Mathlib.Tactic

/-!
# Numeric address of each copied unary PURIFY leaf

The copy-input RAM writer needs a numeric address, not a finite-tree
lookup. For copy indices before `q` the address is the corresponding
fresh leaf; at copy `q` it is the final continuation. The zero-stage
case is the original free root.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyCopyWireNumeric

open StrongSpernerPurifyCopyWireOrder

/-- The original free unary root has the first wire in its two-wire
cycle. -/
theorem freeUnaryRoot_numeric
    {N M : ℕ} (i : Fin N × Fin M) :
    (freeUnaryRoot i).val =
      12 + 2 * (finProdFinEquiv i).val := by
  simp [freeUnaryRoot, freeRootWireCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd, finTwoEquiv]

/-- Gate `copy` emits the low port of the corresponding PURIFY pair. -/
theorem purifyChainLeafWire_numeric
    {N M q : ℕ}
    (i : Fin N × Fin M) (copy : Fin q) :
    (purifyChainLeafWire
      (baseWires := 12 + (N * M) * 2)
      i copy).val =
      (12 + (N * M) * 2) +
        (q * 2) * (finProdFinEquiv i).val +
        2 * copy.val := by
  simp [purifyChainLeafWire,
    purifyChainWireCode, purifyChainPortCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd, finTwoEquiv,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- For positive chain length, the last stage is the high port of
the final PURIFY pair. -/
theorem purifyChainLastStage_numeric
    {N M q : ℕ} (hq : 0 < q)
    (i : Fin N × Fin M) :
    (purifyChainStageWire freeUnaryRoot i
      (Fin.last q)).val =
      (12 + (N * M) * 2) +
        (q * 2) * (finProdFinEquiv i).val +
        2 * (q - 1) + 1 := by
  have hlast : (Fin.last q).val = q := rfl
  have hnonzero : (Fin.last q).val ≠ 0 := by
    omega
  simp [purifyChainStageWire, Nat.ne_of_gt hq,
    purifyChainWireCode, purifyChainPortCode,
    finSumFinEquiv_apply_right,
    Fin.val_natAdd, finTwoEquiv,
    Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm, Nat.mul_comm]

/-- Explicit numeric copy address, with the `q=0` base-root case. -/
def freePurifyCopyWireAddress
    (N M q input copy : ℕ) : ℕ :=
  if q = 0 then 12 + 2 * input
  else if copy < q then
    (12 + (N * M) * 2) +
      (q * 2) * input + 2 * copy
  else
    (12 + (N * M) * 2) +
      (q * 2) * input + 2 * (q - 1) + 1

/-- The numeric formula is extensionally the actual finite-tree wire
selected by the manuscript's copy ordering. -/
theorem freePurifyCopyWire_numeric
    {N M q : ℕ}
    (i : Fin N × Fin M)
    (copy : Fin (q + 1)) :
    (freePurifyCopyWire i copy).val =
      freePurifyCopyWireAddress N M q
        (finProdFinEquiv i).val copy.val := by
  rw [freePurifyCopyWire_eq_branch]
  by_cases hq : q = 0
  · subst q
    have hcopy : copy.val = 0 := by
      have hc := copy.isLt
      omega
    simp [freePurifyCopyWireAddress,
      hcopy, purifyChainStageWire,
      purifyChainWireCode, freeUnaryRoot_numeric]
  · by_cases hcopy : copy.val < q
    · simp [freePurifyCopyWireAddress,
        hq, hcopy,
        purifyChainLeafWire_numeric]
    · simp [freePurifyCopyWireAddress,
        hq, hcopy,
        purifyChainLastStage_numeric
          (Nat.pos_of_ne_zero hq)]

end StrongSpernerPurifyCopyWireNumeric
end FairDivision.FE.Hardness
