import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingBits
import Mathlib.Data.Nat.Size

/-!
# Polynomial output-size bound for rational zero padding

Every rational entry is encoded by a three-bit representation of each symbol
in `rationalBinaryEncoding`, plus one entry separator. The dimension fields
use binary natural lengths. For positive agent and item counts, the padded
instance length is bounded by an explicit cubic expression in the original
length. The zero-item case is handled separately because the table contains
no entries.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Exact entry-bit cost of the rational padded table. -/
theorem paddedRationalTableBitCost_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    tableEntryCost rationalEntryBitCost (paddedRationalValue v) =
      tableEntryCost rationalEntryBitCost v +
        n * dummyCount n m * rationalEntryBitCost 0 :=
  paddedRationalTableEntryCost_eq rationalEntryBitCost v

/-- For positive `n,m`, zero padding has cubic output size in the input
length. The coefficient is the fixed bit cost of an encoded rational zero. -/
theorem paddedRationalInstanceBitCost_le_cubic {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) :
    let S := rationalInstanceBitCost v
    rationalInstanceBitCost (paddedRationalValue v) ≤
      2 * S + S * S + (S * (S * S)) * rationalEntryBitCost 0 := by
  let S := rationalInstanceBitCost v
  have hentries := tableEntryCost_card_le v
  have hnS : n ≤ S := by
    have hnm : n ≤ n * m := by
      calc n = n * 1 := by simp
        _ ≤ n * m := Nat.mul_le_mul_left n hm
    dsimp [S, rationalInstanceBitCost]
    omega
  have hmS : m ≤ S := by
    have hmn : m ≤ n * m := by
      calc m = 1 * m := by simp
        _ ≤ n * m := Nat.mul_le_mul_right m hn
    dsimp [S, rationalInstanceBitCost]
    omega
  have hdmul : dummyCount n m ≤ n * m := by
    unfold dummyCount
    calc
      m * (n - 1) ≤ m * n := Nat.mul_le_mul_left m (Nat.sub_le n 1)
      _ = n * m := by ac_rfl
  have hmnS : n * m ≤ S * S := Nat.mul_le_mul hnS hmS
  have hdS : dummyCount n m ≤ S * S := hdmul.trans hmnS
  have hndS : n * dummyCount n m ≤ S * (S * S) :=
    Nat.mul_le_mul hnS hdS
  have hndbits : n * dummyCount n m * rationalEntryBitCost 0 ≤
      (S * (S * S)) * rationalEntryBitCost 0 :=
    Nat.mul_le_mul_right _ hndS
  have hsize : Nat.size (m + dummyCount n m) ≤ m + dummyCount n m :=
    Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hcost : rationalInstanceBitCost (paddedRationalValue v) =
      Nat.size n + Nat.size (m + dummyCount n m) +
        (tableEntryCost rationalEntryBitCost v +
          n * dummyCount n m * rationalEntryBitCost 0) := by
    simp [rationalInstanceBitCost, paddedRationalTableBitCost_eq]
  change rationalInstanceBitCost (paddedRationalValue v) ≤
    2 * S + S * S + (S * (S * S)) * rationalEntryBitCost 0
  rw [hcost]
  have hS : S = Nat.size n + Nat.size m +
      tableEntryCost rationalEntryBitCost v := rfl
  omega

/-- With no original items, padding introduces no dummy items and leaves the
encoded instance length unchanged. -/
theorem paddedRationalInstanceBitCost_zero_items (n : ℕ)
    (v : Fin n → Fin 0 → ℚ) :
    rationalInstanceBitCost (paddedRationalValue v) =
      rationalInstanceBitCost v := by
  simp [rationalInstanceBitCost, tableEntryCost, dummyCount]

/-- The cubic output-size bound also covers zero-item inputs. The sole
domain premise is that there is at least one agent. -/
theorem paddedRationalInstanceBitCost_le_cubic_all {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ) :
    let S := rationalInstanceBitCost v
    rationalInstanceBitCost (paddedRationalValue v) ≤
      2 * S + S * S + (S * (S * S)) * rationalEntryBitCost 0 := by
  by_cases hm : m = 0
  · subst m
    dsimp
    rw [paddedRationalInstanceBitCost_zero_items]
    omega
  · exact paddedRationalInstanceBitCost_le_cubic hn (Nat.pos_of_ne_zero hm) v

end FairDivision.FE
