import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPFlatCode
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDataHeight
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Bank and code bounds for the source-column LP selector

The only bank indices are a retained matrix entry, source price,
precomputed row expenditure cap, or final surplus budget.  Every
index lies in the source bank, and all source cells have the height
computed from the rational input data.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.FE
open Lax109476Proofs.RationalArithmeticBounds

/-- A matrix descriptor is a literal or a valid source price. -/
theorem matrixCode_bounds {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) (v : Variable n) :
    (matrixCode allowed r v).kind ≤ 3 ∧
    ((matrixCode allowed r v).kind = 3 →
      (matrixCode allowed r v).negative ≤ 1 ∧
      (matrixCode allowed r v).bankIndex <
        (sourceBank Y q M).length) := by
  have hlen := sourceBank_length Y q M
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨g, sign⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, h⟩
              simp only [matrixCode]
              split_ifs <;> simp
          | inr i => simp [matrixCode]
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨i, g⟩
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              simp only [matrixCode]
              split_ifs <;> simp
          | inr j => simp [matrixCode]
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨i, kind⟩
          cases v with
          | inl jg =>
              rcases jg with ⟨j, g⟩
              have hbank : n * n + g.val < (sourceBank Y q M).length := by
                rw [hlen]
                have := g.isLt
                omega
              simp only [matrixCode]
              split_ifs <;> simp [hbank]
          | inr j =>
              simp only [matrixCode]
              split_ifs <;> simp
      | inr one =>
          cases v <;> simp [matrixCode]

/-- A right-side descriptor is a literal or an in-range bank read. -/
theorem boundCode_bounds {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) :
    (boundCode r).kind ≤ 3 ∧
    ((boundCode r).kind = 3 →
      (boundCode r).negative ≤ 1 ∧
      (boundCode r).bankIndex <
        (sourceBank Y q M).length) := by
  have hlen := sourceBank_length Y q M
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨g, sign⟩
          simp only [boundCode]
          split_ifs <;> simp
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨i, g⟩
          have hindex : i.val * n + g.val < n * n := by
            have h := (finProdFinEquiv (i, g)).isLt
            simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h
          have hbank : i.val * n + g.val < (sourceBank Y q M).length := by
            rw [hlen]
            omega
          simp only [boundCode]
          split_ifs <;> simp [hbank]
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨i, kind⟩
          have hbank : n * n + n + i.val < (sourceBank Y q M).length := by
            rw [hlen]
            have := i.isLt
            omega
          simp only [boundCode]
          split_ifs <;> simp [hbank]
      | inr one =>
          simp [boundCode, hlen]

/-- Every flat query code can be executed by the common selector. -/
theorem flatCode_bounds {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (t : Fin (entryCount n)) :
    (flatCode allowed t).kind ≤ 3 ∧
    ((flatCode allowed t).kind = 3 →
      (flatCode allowed t).negative ≤ 1 ∧
      (flatCode allowed t).bankIndex <
        (sourceBank Y q M).length) := by
  unfold flatCode
  dsimp only
  split_ifs
  · exact matrixCode_bounds allowed Y q M _ _
  · exact boundCode_bounds Y q M _
  · simp [objectiveCode]

/-- The source bank is uniformly height-bounded by its input and
derived-coordinate heights. -/
theorem sourceBank_height {n HY HQ HM : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hM : Height M HM) :
    ∀ z ∈ sourceBank Y q M,
      Height z
        (queryHeight HY HQ
          (priceCapHeight q HY HQ HM)
          (budgetHeight q HY)) := by
  intro z hz
  let H := queryHeight HY HQ
    (priceCapHeight q HY HQ HM)
    (budgetHeight q HY)
  have hYmono : HY ≤ H := by
    dsimp [H, queryHeight]
    omega
  have hqmono : HQ ≤ H := by
    dsimp [H, queryHeight]
    omega
  have hcapmono :
      priceCapHeight q HY HQ HM ≤ H := by
    dsimp [H, queryHeight]
    omega
  have hbudgetmono : budgetHeight q HY ≤ H := by
    dsimp [H, queryHeight]
    omega
  simp only [sourceBank, List.append_assoc, List.mem_append,
    List.mem_singleton] at hz
  rcases hz with hYcell | hrest
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hYcell
    let ig := finProdFinEquiv.symm t
    exact height_mono (Y ig.1 ig.2)
      (hY ig.1 ig.2) hYmono
  rcases hrest with hqcell | hrest
  · obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hqcell
    exact height_mono (q g) (hq g) hqmono
  rcases hrest with hcapcell | hbudgetCell
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcapcell
    exact height_mono (rowPriceCap Y q M i)
      (rowPriceCap_height Y q M hY hq hM i)
      hcapmono
  · subst z
    exact height_mono (surplusBudget Y q)
      (surplusBudget_height Y q hY)
      hbudgetmono

end SourceColumnLP
end FairDivision.FE.Hardness
