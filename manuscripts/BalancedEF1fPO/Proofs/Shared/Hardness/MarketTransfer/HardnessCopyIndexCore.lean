import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # The original pure finite-copy quotient and population range proofs -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Physical copied-item indices put the copy label in the low-order
position and the expanded good in the high-order position. -/
theorem expandedPhysicalCopy_val
    {A Q : ℕ} (g : Fin A) (c : Fin Q) :
    (finProdFinEquiv (g, c)).val = Q * g.val + c.val := by
  simp [finProdFinEquiv] <;> omega

/-- A copied item has its expanded original-good index as quotient. -/
theorem expandedPhysicalCopy_div
    {A Q : ℕ} (hQ : 0 < Q)
    (g : Fin A) (c : Fin Q) :
    (finProdFinEquiv (g, c)).val / Q = g.val := by
  rw [expandedPhysicalCopy_val]
  rw [Nat.add_comm]
  rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt c.isLt, Nat.zero_add]


/-- Original copied-agent and original-good block positions are decoded
by quotienting their low-order copy labels. -/
theorem originalBlock_div_copy
    {n k : ℕ} (hk : 0 < k)
    (i h : Fin n) (a c : Fin k) :
    (k * i.val + a.val) / k = i.val ∧
      (k * h.val + c.val) / k = h.val := by
  constructor
  · rw [Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
  · rw [Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt c.isLt, Nat.zero_add]


/-- A row-major copy of a finite source index remains inside its
`n*k` population block. -/
theorem copiedBlockIndex_lt
    {n k : ℕ} (i : Fin n) (c : Fin k) :
    k * i.val + c.val < n * k := by
  calc
    k * i.val + c.val < k * i.val + k :=
      Nat.add_lt_add_left c.isLt _
    _ = (i.val + 1) * k := by ring
    _ ≤ n * k :=
      Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)


end FairDivision.FE.Hardness
