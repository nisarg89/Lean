import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceDistanceBounds
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessZeroPriceColumnFill
import FairDivision.Finite.ExactFairness.SupportedTransportationSelectedFill

/-!
# Source-column completion with the manuscript's price budget

First assign positive-price missing column mass to allowed matching
owners. Its total mass is the selected shortfall, so the expenditure
added to any row is at most the maximum price times that shortfall.
Then fill zero-price columns without changing expenditure or raising
row surplus.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The two column-filling stages with an explicit row expenditure
estimate. This is the part of the Section 4 recovery preceding the
support-preserving row correction. -/
theorem exists_sourceColumnFill_withBudget {n : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ)
    (f : Fin n → Fin n) (M : ℝ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOn
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g) (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M) :
    ∃ Yfull : Fin n → Fin n → ℝ,
      IsColumnStochastic Yfull ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      (∀ i, (∑ g : Fin n, q g * Yfull i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g)) ∧
      (∑ i : Fin n, rowSurplus Yfull i) ≤
        (∑ i : Fin n, rowSurplus Y i) +
          (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0),
            columnShortfall Y g) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  have howner : ∀ g ∈ S,
      (q g = 0 ∨ 0 < u (f g) g) := by
    intro g _
    exact hfAllowed g
  obtain ⟨Y₁, hY₁nonneg, hY₁support, hY₁col,
      hY₁selected, _hY₁fixed, hY₁mono, hY₁surplus,
      hY₁l1⟩ :=
    exists_selectedColumnFill
      (fun i g => q g = 0 ∨ 0 < u i g)
      Y S f hYnonneg hcol hSupport howner
  have hpaidFull : ∀ g, q g ≠ 0 →
      (∑ i : Fin n, Y₁ i g) = 1 := by
    intro g hq
    exact hY₁selected g (by simp [S, hq])
  obtain ⟨Yfull, hYfull, hYfullSupport, hYfullSurplus,
      hYfullMono, _hYfullPaid, hYfullExpense,
      _hYfullL1⟩ :=
    exists_zeroPriceColumnFill u q Y₁ hY₁nonneg
      hY₁col hY₁support hpaidFull
  have hpriceY₁ (i : Fin n) :
      (∑ g : Fin n, q g * Y₁ i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * (∑ g ∈ S, columnShortfall Y g) := by
    apply weightedRow_le_add_totalL1 q Y Y₁ M
      (∑ g ∈ S, columnShortfall Y g)
      hq0 hqM hM
    exact le_of_eq hY₁l1
  have hsurplus :
      (∑ i : Fin n, rowSurplus Yfull i) ≤
      (∑ i : Fin n, rowSurplus Y i) +
        ∑ g ∈ S, columnShortfall Y g := by
    calc
      _ ≤ ∑ i : Fin n, rowSurplus Y₁ i := by
        apply Finset.sum_le_sum
        intro i _
        exact hYfullSurplus i
      _ ≤ _ := hY₁surplus
  refine ⟨Yfull, hYfull, hYfullSupport, ?_, ?_, hsurplus⟩
  · intro i g
    exact (hY₁mono i g).trans (hYfullMono i g)
  · intro i
    rw [hYfullExpense i]
    exact hpriceY₁ i

end FairDivision.FE.Hardness
