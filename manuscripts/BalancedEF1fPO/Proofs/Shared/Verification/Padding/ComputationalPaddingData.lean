import FairDivision.Definitions

/-! Pure zero-padding data and dimension arithmetic, with no existence theorem. Declarations and proofs are moved unchanged from their original
facades; those facades import this core. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- Number of zero-valued dummy items in the manuscript's padding. -/
def dummyCount (n m : ℕ) : ℕ := m * (n - 1)

/-- Add zero-valued dummy items after the original item indices. -/
def paddedValue {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    Fin n → Fin (m + dummyCount n m) → ℝ :=
  fun i => Fin.append (v i) (fun _ => 0)

/-- Delete the dummy items from an integral padded allocation. -/
def projectPaddedAllocation {n m : ℕ}
    (A : Allocation n (m + dummyCount n m)) : Allocation n m :=
  fun g => A (Fin.castAdd (dummyCount n m) g)

/-- The same zero padding on a rational valuation table. -/
def paddedRationalValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    Fin n → Fin (m + dummyCount n m) → ℚ :=
  fun i => Fin.append (v i) (fun _ => 0)

/-- For a positive number of agents, padding an `m`-item instance creates
exactly `n*m` items. -/
theorem paddedItemCount_eq (n m : ℕ) (hn : 0 < n) :
    m + dummyCount n m = n * m := by
  have hpred : n - 1 + 1 = n :=
    Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)
  unfold dummyCount
  calc
    m + m * (n - 1) = m * ((n - 1) + 1) := by ring
    _ = n * m := by rw [hpred]; ring

/-- The explicit padded valuation table contains `n²m` entries. -/
theorem paddedTableEntryCount_eq (n m : ℕ) (hn : 0 < n) :
    n * (m + dummyCount n m) = n * n * m := by
  rw [paddedItemCount_eq n m hn]
  ring

end FairDivision.FE
