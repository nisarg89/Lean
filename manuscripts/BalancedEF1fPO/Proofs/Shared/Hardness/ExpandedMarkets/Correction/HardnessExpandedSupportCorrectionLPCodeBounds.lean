import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPFlatCode
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPHeight
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Bank and code bounds for the correction LP selector

Every descriptor kind is in the shared four-way alphabet.  Its only
bank indices are completed source entries and the final distance
budget.  The rational bank has the same height as the flat program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.FE
open Lax109476Proofs.RationalArithmeticBounds

/-- Literal matrix codes never read the rational source bank. -/
theorem matrixCode_bounds {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) (v : Variable n) :
    (matrixCode allowed r v).kind ≤ 3 ∧
    ((matrixCode allowed r v).kind = 3 →
      (matrixCode allowed r v).negative ≤ 1 ∧
      (matrixCode allowed r v).bankIndex <
        (sourceBank Y budget).length) := by
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      cases v with
      | inl ig =>
          rcases ig with ⟨i, g⟩
          by_cases hgk : g = k <;> by_cases hik : i = k <;>
            fin_cases t <;> simp [matrixCode, hgk, hik]
      | inr ig => simp [matrixCode]
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ig, t⟩
          rcases ig with ⟨i, g⟩
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              by_cases hji : j = i <;> by_cases hhg : h = g <;>
                fin_cases t <;> cases ha : allowed i g <;>
                  simp [matrixCode, hji, hhg, ha]
          | inr jh =>
              rcases jh with ⟨j, h⟩
              by_cases hji : j = i <;> by_cases hhg : h = g <;>
                fin_cases t <;> simp [matrixCode, hji, hhg]
      | inr one =>
          cases v <;>
            simp [matrixCode]

/-- A bank right side is either a valid source entry or the budget. -/
theorem boundCode_bounds {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) :
    (boundCode r).kind ≤ 3 ∧
    ((boundCode r).kind = 3 →
      (boundCode r).negative ≤ 1 ∧
      (boundCode r).bankIndex <
        (sourceBank Y budget).length) := by
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      fin_cases t <;> simp [boundCode]
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ig, t⟩
          rcases ig with ⟨i, g⟩
          have hindex : i.val * n + g.val < n * n := by
            have h := (finProdFinEquiv (i, g)).isLt
            simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
          have hbank : i.val * n + g.val < (sourceBank Y budget).length := by
            rw [sourceBank_length]
            omega
          fin_cases t <;> simp [boundCode, hbank]
      | inr one =>
          simp [boundCode, sourceBank_length]

/-- The flat cursor's code is valid for the generic selector. -/
theorem flatCode_bounds {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (t : Fin (entryCount n)) :
    (flatCode allowed t).kind ≤ 3 ∧
    ((flatCode allowed t).kind = 3 →
      (flatCode allowed t).negative ≤ 1 ∧
      (flatCode allowed t).bankIndex <
        (sourceBank Y budget).length) := by
  unfold flatCode
  dsimp only
  split_ifs
  · exact matrixCode_bounds allowed Y budget _ _
  · exact boundCode_bounds Y budget _
  · simp [objectiveCode]

/-- Every rational source-bank cell meets the height required by the
classified rational coefficient executor. -/
theorem sourceBank_height {n H K : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (hY : ∀ i g, Height (Y i g) H)
    (hbudget : Height budget K) :
    ∀ q ∈ sourceBank Y budget,
      Height q (queryHeight H K) := by
  intro q hq
  simp only [sourceBank, List.mem_append,
    List.mem_singleton] at hq
  rcases hq with hentry | hbudgetCell
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hentry
    let ig := finProdFinEquiv.symm t
    exact height_mono (Y ig.1 ig.2)
      (hY ig.1 ig.2)
      (by dsimp [queryHeight]; omega)
  · subst q
    exact height_mono budget hbudget
      (by dsimp [queryHeight]; omega)

end SupportCorrectionLP
end FairDivision.FE.Hardness
