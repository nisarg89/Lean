import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalColumnFill
import Mathlib.Tactic

/-!
# Exact rational selected-column completion properties

The first FE recovery completion step is a direct matched-column
update. These facts keep the algebra in `ℚ`, so the output can later be
serialized without invoking an existence choice over real matrices.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalColumnFill

/-- Exact new column sum after the selected-column update. -/
theorem fillSelectedColumnsRat_column_sum {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (g : Fin n) :
    (∑ i : Fin n, fillSelectedColumnsRat Y S f i g) =
      (∑ i : Fin n, Y i g) +
        if g ∈ S then columnShortfallRat Y g else 0 := by
  classical
  by_cases hg : g ∈ S <;>
    simp [fillSelectedColumnsRat,
      Finset.sum_add_distrib, hg]

/-- Every selected column is filled exactly to one. -/
theorem fillSelectedColumnsRat_selected_full {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (g : Fin n) (hg : g ∈ S) :
    (∑ i : Fin n, fillSelectedColumnsRat Y S f i g) = 1 := by
  rw [fillSelectedColumnsRat_column_sum, if_pos hg]
  unfold columnShortfallRat
  ring

/-- All columns outside the selected set are left pointwise unchanged. -/
theorem fillSelectedColumnsRat_unselected {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n) (i g : Fin n)
    (hg : g ∉ S) :
    fillSelectedColumnsRat Y S f i g = Y i g := by
  simp [fillSelectedColumnsRat, hg]

/-- The rational update preserves entrywise nonnegativity when the
original columns have at most unit mass. -/
theorem fillSelectedColumnsRat_nonneg {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n)
    (hY : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i g : Fin n) :
    0 ≤ fillSelectedColumnsRat Y S f i g := by
  have hshort : 0 ≤ columnShortfallRat Y g := by
    unfold columnShortfallRat
    linarith [hcol g]
  unfold fillSelectedColumnsRat
  split_ifs <;> linarith [hY i g]

/-- A new positive entry can only appear at the named allowed owner.
This is the direct rational support argument for the first stage. -/
theorem fillSelectedColumnsRat_supported {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n)
    (hY : ∀ i g, Y i g ≠ 0 → E i g)
    (howner : ∀ g ∈ S, E (f g) g)
    (i g : Fin n)
    (hnew : fillSelectedColumnsRat Y S f i g ≠ 0) :
    E i g := by
  classical
  by_cases h : g ∈ S ∧ i = f g
  · simpa [h.2] using howner g h.1
  · have heq : fillSelectedColumnsRat Y S f i g = Y i g := by
      simp [fillSelectedColumnsRat, h]
    exact hY i g (by simpa [heq] using hnew)

/-- The selected update is pointwise monotone. -/
theorem fillSelectedColumnsRat_mono {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (f : Fin n → Fin n)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (i g : Fin n) :
    Y i g ≤ fillSelectedColumnsRat Y S f i g := by
  have hshort : 0 ≤ columnShortfallRat Y g := by
    unfold columnShortfallRat
    linarith [hcol g]
  unfold fillSelectedColumnsRat
  split_ifs <;> linarith

end RationalColumnFill
end FairDivision.FE.Hardness
