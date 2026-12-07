import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLP
import Mathlib.Tactic

/-!
# Physical row-major layout of the source-column LP

The array producer writes column quota, entry restriction, row budget,
and total-surplus rows in that order.  These index equations identify
its numeric loop coordinates with the exact rational LP program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

/-- Exact source-column LP matrix dimensions. -/
theorem row_card (n : ℕ) :
    Fintype.card (Constraint n) =
      (n * 2 + (n * n) * 2) + (n * 2 + 1) := by
  simp [Constraint]

theorem var_card (n : ℕ) :
    Fintype.card (Variable n) = n * n + n := by
  simp [Variable]

/-- Column quota rows are first. -/
theorem columnRow_index (n : ℕ)
    (g : Fin n) (t : Fin 2) :
    ((rowEquiv n) (.inl (.inl (g, t)))).val =
      g.val * 2 + t.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    finProdFinEquiv] <;> ring

/-- Entry restrictions follow the column rows. -/
theorem entryRow_index (n : ℕ)
    (i g : Fin n) (t : Fin 2) :
    ((rowEquiv n) (.inl (.inr ((i, g), t)))).val =
      n * 2 + (i.val * n + g.val) * 2 + t.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    finProdFinEquiv, Fin.val_natAdd] <;> ring

/-- Row-surplus and expenditure rows follow all entry restrictions. -/
theorem buyerRow_index (n : ℕ)
    (i : Fin n) (t : Fin 2) :
    ((rowEquiv n) (.inr (.inl (i, t)))).val =
      n * 2 + (n * n) * 2 + i.val * 2 + t.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    finProdFinEquiv, Fin.val_natAdd] <;> ring

/-- The final row is the total surplus budget. -/
theorem budgetRow_index (n : ℕ) :
    ((rowEquiv n) (.inr (.inr ()))).val =
      n * 2 + (n * n) * 2 + n * 2 := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    Fin.val_natAdd] <;> ring

/-- Completed source entries are row-major. -/
theorem entryVar_index (n : ℕ)
    (i g : Fin n) :
    ((varEquiv n) (.inl (i, g))).val =
      i.val * n + g.val := by
  simp [varEquiv, varOrder, finSumFinEquiv,
    finProdFinEquiv] <;> ring

/-- Row-surplus slacks occupy the final `n` columns. -/
theorem surplusVar_index (n : ℕ)
    (i : Fin n) :
    ((varEquiv n) (.inr i)).val = n * n + i.val := by
  simp [varEquiv, varOrder, finSumFinEquiv,
    Fin.val_natAdd]

/-- The explicit codes read the same coefficient, bound, and objective
as the semantic source-column program. -/
theorem physical_entries {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) (v : Variable n) :
    (program allowed Y q M).A
      ((rowEquiv n) r) ((varEquiv n) v) =
        matrix allowed q r v ∧
    (program allowed Y q M).b ((rowEquiv n) r) =
      bound Y q M r ∧
    (program allowed Y q M).c ((varEquiv n) v) = 0 := by
  constructor
  · simp [program]
  constructor <;> simp [program]

end SourceColumnLP
end FairDivision.FE.Hardness
