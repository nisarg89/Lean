import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-!
# Polynomial Boolean threshold table for one unary coordinate

The table has rows for input prefixes and columns for thresholds. A
cell `(k,r)` says whether the first `k` input bits contain at least `r`
ones. The two gates in an interior cell implement the recurrence
`T(k,r) = T(k-1,r) OR (T(k-1,r-1) AND input(k-1))`.
The gate array is actual finite data, with `M + 2(M+1)^2` gates.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Index a row, threshold, and local AND/OR gate in row-major order. -/
def unaryThresholdCellCode (M : ℕ) :
    ((Fin (M + 1) × Fin (M + 1)) × Fin 2) ≃
      Fin (((M + 1) * (M + 1)) * 2) :=
  (Equiv.prodCongr finProdFinEquiv
    (Equiv.refl (Fin 2))).trans finProdFinEquiv

/-- Input gates precede the two-gate threshold table. -/
def unaryThresholdGateCode (M : ℕ) :
    (Fin M ⊕ ((Fin (M + 1) × Fin (M + 1)) × Fin 2)) ≃
      Fin (M + ((M + 1) * (M + 1)) * 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin M))
    (unaryThresholdCellCode M)).trans finSumFinEquiv

/-- Gate address of an input bit. -/
def unaryThresholdInputGate {M : ℕ} (j : Fin M) :
    Fin (M + ((M + 1) * (M + 1)) * 2) :=
  unaryThresholdGateCode M (.inl j)

/-- Gate address of one table cell's AND (`slot=0`) or OR (`slot=1`). -/
def unaryThresholdCellGate {M : ℕ}
    (k r : Fin (M + 1)) (slot : Fin 2) :
    Fin (M + ((M + 1) * (M + 1)) * 2) :=
  unaryThresholdGateCode M (.inr ((k, r), slot))

/-- The materialized threshold bit of a table cell. -/
def unaryThresholdBitGate {M : ℕ}
    (k r : Fin (M + 1)) :
    Fin (M + ((M + 1) * (M + 1)) * 2) :=
  unaryThresholdCellGate k r 1

/-- The actual gate table, including constants on empty/zero and
out-of-range threshold cells. -/
def unaryThresholdCircuit (M : ℕ) :
    FairDivision.FE.BoolCircuit M (M + 1)
      (M + ((M + 1) * (M + 1)) * 2) where
  gate g :=
    match (unaryThresholdGateCode M).symm g with
    | .inl j => .input j
    | .inr ((k, r), slot) =>
        if hk : k.val = 0 then
          .constant (decide (r.val = 0))
        else if hr0 : r.val = 0 then
          .constant true
        else if hrlarge : k.val < r.val then
          .constant false
        else if hslot : slot.val = 0 then
          .conj
            (unaryThresholdBitGate
              (⟨k.val - 1, by omega⟩ : Fin (M + 1))
              (⟨r.val - 1, by omega⟩ : Fin (M + 1)))
            (unaryThresholdInputGate
              (⟨k.val - 1, by omega⟩ : Fin M))
        else
          .disj
            (unaryThresholdBitGate
              (⟨k.val - 1, by omega⟩ : Fin (M + 1)) r)
            (unaryThresholdCellGate k r 0)
  output r := unaryThresholdBitGate
    (⟨M, by omega⟩ : Fin (M + 1)) r

/-- An input gate sits before every cell gate. -/
theorem unaryThreshold_input_before_cell {M : ℕ}
    (j : Fin M) (k r : Fin (M + 1)) (slot : Fin 2) :
    (unaryThresholdInputGate j).val <
      (unaryThresholdCellGate k r slot).val := by
  simp [unaryThresholdInputGate, unaryThresholdCellGate,
    unaryThresholdGateCode, unaryThresholdCellCode,
    finSumFinEquiv, finProdFinEquiv] <;> omega

/-- Earlier prefix rows occur before later prefix rows, at every
threshold and local gate slot. -/
theorem unaryThreshold_earlier_row
    {M : ℕ} (a b ra rb : Fin (M + 1))
    (sa sb : Fin 2) (hab : a.val < b.val) :
    (unaryThresholdCellGate a ra sa).val <
      (unaryThresholdCellGate b rb sb).val := by
  have hra : ra.val < M + 1 := ra.isLt
  have hrb : rb.val < M + 1 := rb.isLt
  have hsa : sa.val < 2 := sa.isLt
  have hsb : sb.val < 2 := sb.isLt
  have hShift : (M+1)*(a.val+1)≤(M+1)*b.val :=
    Nat.mul_le_mul_left (M+1) (Nat.succ_le_of_lt hab)
  have hRow : (M+1)*a.val+ra.val<(M+1)*b.val := by
    nlinarith
  simp [unaryThresholdCellGate, unaryThresholdGateCode,
    unaryThresholdCellCode, finSumFinEquiv,
    finProdFinEquiv] <;> omega

/-- In one cell, its AND gate precedes its OR gate. -/
theorem unaryThreshold_and_before_or
    {M : ℕ} (k r : Fin (M + 1)) :
    (unaryThresholdCellGate k r 0).val <
      (unaryThresholdCellGate k r 1).val := by
  simp [unaryThresholdCellGate, unaryThresholdGateCode,
    unaryThresholdCellCode, finSumFinEquiv,
    finProdFinEquiv]

/-- Every Boolean reference in the table points backward. -/
theorem unaryThresholdCircuit_wellScoped (M : ℕ) :
    (unaryThresholdCircuit M).WellScoped := by
  intro g
  obtain ⟨h, hg⟩ := (unaryThresholdGateCode M).surjective g
  cases h with
  | inl h =>
      subst g
      simp only [unaryThresholdCircuit, Equiv.symm_apply_apply,
        FairDivision.FE.BoolGate.WellScoped]
  | inr h =>
    obtain ⟨⟨k, r⟩, slot⟩ := h
    subst g
    change ((unaryThresholdCircuit M).gate
      (unaryThresholdCellGate k r slot)).WellScoped (unaryThresholdCellGate k r slot)
    by_cases hk : k.val = 0
    · simp only [unaryThresholdCircuit, unaryThresholdCellGate,
        Equiv.symm_apply_apply, dif_pos hk, if_pos hk,
        FairDivision.FE.BoolGate.WellScoped]
    by_cases hr0 : r.val = 0
    · simp only [unaryThresholdCircuit, unaryThresholdCellGate,
        Equiv.symm_apply_apply, dif_neg hk, if_neg hk,
        dif_pos hr0, if_pos hr0, FairDivision.FE.BoolGate.WellScoped]
    by_cases hrlarge : k.val < r.val
    · simp only [unaryThresholdCircuit, unaryThresholdCellGate,
        Equiv.symm_apply_apply, dif_neg hk, if_neg hk,
        dif_neg hr0, if_neg hr0, dif_pos hrlarge, if_pos hrlarge,
        FairDivision.FE.BoolGate.WellScoped]
    have hprev : k.val - 1 < k.val := by omega
    by_cases hslot : slot.val = 0
    · simp only [unaryThresholdCircuit, unaryThresholdCellGate,
        Equiv.symm_apply_apply, dif_neg hk, if_neg hk,
        dif_neg hr0, if_neg hr0, dif_neg hrlarge, if_neg hrlarge,
        dif_pos hslot, if_pos hslot, FairDivision.FE.BoolGate.WellScoped]
      exact ⟨unaryThreshold_earlier_row
          (⟨k.val - 1, by omega⟩ : Fin (M + 1))
          k (⟨r.val - 1, by omega⟩ : Fin (M + 1))
          r 1 slot hprev,
        unaryThreshold_input_before_cell
          (⟨k.val - 1, by omega⟩ : Fin M) k r slot⟩
    · have hs : slot = (1 : Fin 2) := by
        apply Fin.ext
        have hlt := slot.isLt
        omega
      simp only [unaryThresholdCircuit, unaryThresholdCellGate,
        Equiv.symm_apply_apply, dif_neg hk, if_neg hk,
        dif_neg hr0, if_neg hr0, dif_neg hrlarge, if_neg hrlarge,
        dif_neg hslot, if_neg hslot, FairDivision.FE.BoolGate.WellScoped]
      refine ⟨unaryThreshold_earlier_row
          (⟨k.val - 1, by omega⟩ : Fin (M + 1)) k r r 1 slot hprev, ?_⟩
      simpa only [hs, unaryThresholdCellGate] using
        (unaryThreshold_and_before_or (M := M) k r)

end FairDivision.FE.Hardness
