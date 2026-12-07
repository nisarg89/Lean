import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPRows
import Mathlib.Tactic

/-!
# Decode a valid source-column LP primal

Any feasible rational primal has the exact completion properties needed
by the later row-correction LP.  The proof reads the generic finite LP
rows rather than trusting a separate informal interpretation of its
matrix.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax109476.LinearProgram
open RationalPathMove
open RationalColumnFill

/-- The solver primal's completed matrix is column stochastic,
allowed, and retains the original source mass.  Its row surplus and
spending satisfy the encoded quantitative budgets. -/
theorem feasible_primal_completion {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (z : Fin (Fintype.card (Variable n)) → ℚ)
    (hz : PrimalFeasible (program allowed Y q M) z) :
    IsColumnStochasticRat (completed z) ∧
      SupportedOnRat
        (fun i g => allowed i g = true) (completed z) ∧
      (∀ i g, Y i g ≤ completed z i g) ∧
      (∑ i : Fin n, rowSurplusRat (completed z) i) ≤
        surplusBudget Y q ∧
      (∀ i, (∑ g : Fin n,
          q g * completed z i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q) := by
  have hnonneg : ∀ i g, 0 ≤ completed z i g := by
    intro i g
    exact hz.1 ((varEquiv n) (.inl (i, g)))
  have hslack0 : ∀ i, 0 ≤ surplus z i := by
    intro i
    exact hz.1 ((varEquiv n) (.inr i))
  have hupper : ∀ g,
      (∑ i : Fin n, completed z i g) ≤ 1 := by
    intro g
    have h := hz.2 ((rowEquiv n) (.inl (.inl (g, 0))))
    rw [rowValue_program_eq_native, columnUpperRow] at h
    simpa [program, bound] using h
  have hlower : ∀ g,
      1 ≤ (∑ i : Fin n, completed z i g) := by
    intro g
    have h := hz.2 ((rowEquiv n) (.inl (.inl (g, 1))))
    rw [rowValue_program_eq_native, columnLowerRow] at h
    have lower : -(∑ i : Fin n, completed z i g) ≤ (-1 : ℚ) := by
      simpa [program, bound] using h
    linarith
  have hcol : ∀ g,
      (∑ i : Fin n, completed z i g) = 1 := by
    intro g
    exact le_antisymm (hupper g) (hlower g)
  have hmono : ∀ i g, Y i g ≤ completed z i g := by
    intro i g
    have h := hz.2 ((rowEquiv n)
      (.inl (.inr ((i, g), 0))))
    rw [rowValue_program_eq_native, retainedEntryRow] at h
    have retained : -completed z i g ≤ -Y i g := by
      simpa [program, bound] using h
    linarith
  have hsupport : SupportedOnRat
      (fun i g => allowed i g = true) (completed z) := by
    intro i g hentry
    by_cases hallowed : allowed i g = true
    · exact hallowed
    · have hrow := hz.2 ((rowEquiv n)
        (.inl (.inr ((i, g), 1))))
      rw [rowValue_program_eq_native, supportRow] at hrow
      simp [hallowed, program, bound] at hrow
      have hzero : completed z i g = 0 :=
        le_antisymm hrow (hnonneg i g)
      exact False.elim (hentry hzero)
  have hrowSlack : ∀ i,
      rowSurplusRat (completed z) i ≤ surplus z i := by
    intro i
    have h := hz.2 ((rowEquiv n)
      (.inr (.inl (i, 0))))
    rw [rowValue_program_eq_native, rowSurplusRow] at h
    have row : (∑ g : Fin n, completed z i g) - surplus z i ≤ (1 : ℚ) := by
      simpa [program, bound] using h
    unfold rowSurplusRat
    apply max_le
    · linarith
    · exact hslack0 i
  have htotal : (∑ i : Fin n, surplus z i) ≤
      surplusBudget Y q := by
    have h := hz.2 ((rowEquiv n) (.inr (.inr ())))
    rw [rowValue_program_eq_native, totalSurplusRow] at h
    simpa [program, bound] using h
  have hsurplus :
      (∑ i : Fin n, rowSurplusRat (completed z) i) ≤
        surplusBudget Y q := by
    calc
      _ ≤ ∑ i : Fin n, surplus z i := by
        apply Finset.sum_le_sum
        intro i _
        exact hrowSlack i
      _ ≤ _ := htotal
  have hprice : ∀ i,
      (∑ g : Fin n, q g * completed z i g) ≤
        (∑ g : Fin n, q g * Y i g) +
          M * selectedDeficit Y q := by
    intro i
    have h := hz.2 ((rowEquiv n)
      (.inr (.inl (i, 1))))
    rw [rowValue_program_eq_native, priceRow] at h
    simpa [program, bound] using h
  exact ⟨⟨hnonneg, hcol⟩, hsupport,
    hmono, hsurplus, hprice⟩

end SourceColumnLP
end FairDivision.FE.Hardness
