import FairDivision.Finite.ExactFairness.SupportedTransportationColumnFill
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessAllowedMatching

/-!
# Filling zero-price source-good columns

Once the missing mass of every positive-price source good has been
assigned to an allowed neighbor, only zero-price columns can remain
short. Those columns are adjacent to every source agent. The generic
rank-one correction fills them while preserving allowed support and
without increasing the total row surplus.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's zero-price column-fill step, with exact mass added
and pointwise row-surplus monotonicity. -/
theorem exists_zeroPriceColumnFill {n : ℕ}
    (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : FairDivision.Finite.SupportedOn
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hpositiveFull : ∀ g, q g ≠ 0 → (∑ i : Fin n, Y i g) = 1) :
    ∃ Z : Fin n → Fin n → ℝ,
      FairDivision.Finite.IsColumnStochastic Z ∧
      FairDivision.Finite.SupportedOn
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, FairDivision.Finite.rowSurplus Z i ≤
        FairDivision.Finite.rowSurplus Y i) ∧
      (∀ i g, Y i g ≤ Z i g) ∧
      (∀ i g, q g ≠ 0 → Z i g = Y i g) ∧
      (∀ i, (∑ g : Fin n, q g * Z i g) =
        ∑ g : Fin n, q g * Y i g) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
        ∑ g : Fin n, FairDivision.Finite.columnShortfall Y g := by
  obtain ⟨Z, hZ, hSupportZ, hsurplus, hmono, hfixed, hl1⟩ :=
    FairDivision.Finite.exists_columnFill_preserves_surplus
      (fun i g => q g = 0 ∨ 0 < u i g) Y hYnonneg hcol hSupport
      (by
        intro i g hc
        by_cases hq : q g = 0
        · exact Or.inl hq
        · have hzero : FairDivision.Finite.columnShortfall Y g = 0 := by
            unfold FairDivision.Finite.columnShortfall
            rw [hpositiveFull g hq]
            ring
          exact False.elim ((ne_of_gt hc) hzero))
  have hfixedPaid (i g : Fin n) (hq : q g ≠ 0) : Z i g = Y i g := by
    apply hfixed
    unfold FairDivision.Finite.columnShortfall
    rw [hpositiveFull g hq]
    ring
  refine ⟨Z, hZ, hSupportZ, hsurplus, hmono, hfixedPaid, ?_, hl1⟩
  intro i
  apply Finset.sum_congr rfl
  intro g _
  by_cases hq : q g = 0
  · simp [hq]
  · rw [hfixedPaid i g hq]

end FairDivision.FE.Hardness
