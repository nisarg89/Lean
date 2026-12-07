import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowKindRAM
import Mathlib.Tactic

/-!
# Interval bounds recovered from the FE base-row kind

The eight kind codes are tied to disjoint numeric intervals. The first
branch in particular gives the `r < n*m` proof required by the costed
dual-row quotient/remainder command.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBaseRowKindRAM

theorem kind_zero_iff (n m r : ℕ) :
    baseKind n m r = 0 ↔ r < n * m := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> omega
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_one_iff (n m r : ℕ) :
    baseKind n m r = 1 ↔
      n * m ≤ r ∧ r < n * m + n := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_two_iff (n m r : ℕ) :
    baseKind n m r = 2 ↔
      n * m + n ≤ r ∧ r < n * m + 2 * n := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_three_iff (n m r : ℕ) :
    baseKind n m r = 3 ↔
      n * m + 2 * n ≤ r ∧ r < n * m + 2 * n + m := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_four_iff (n m r : ℕ) :
    baseKind n m r = 4 ↔
      n * m + 2 * n + m ≤ r ∧
        r < n * m + 2 * n + 2 * m := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_five_iff (n m r : ℕ) :
    baseKind n m r = 5 ↔
      n * m + 2 * n + 2 * m ≤ r ∧
        r < n * m + 3 * n + 2 * m := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_six_iff (n m r : ℕ) :
    baseKind n m r = 6 ↔
      n * m + 3 * n + 2 * m ≤ r ∧
        r < n * m + 4 * n + 2 * m := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

theorem kind_seven_iff (n m r : ℕ)
    (hr : r < spernerQPRowCount n m) :
    baseKind n m r = 7 ↔
      n * m + 4 * n + 2 * m ≤ r := by
  constructor
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0 at h
    split_ifs at h <;> omega
  · intro h
    unfold baseKind e6 e5 e4 e3 e2 e1 e0
    split_ifs <;> omega

end FairDivision.FE.SpernerQPBaseRowKindRAM
