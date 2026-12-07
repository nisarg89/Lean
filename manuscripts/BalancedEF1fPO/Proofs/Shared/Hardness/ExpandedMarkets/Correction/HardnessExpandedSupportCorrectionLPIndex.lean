import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLP
import Mathlib.Tactic

/-!
# Physical row-major layout of the rational correction LP

Quota rows, local entry/error rows, and the final distance budget have
explicit numeric addresses.  The corrected entries and their absolute-
distance slacks occupy the two row-major variable banks.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

/-- Exact correction LP dimensions. -/
theorem row_card (n : ℕ) :
    Fintype.card (Constraint n) =
      n * 4 + ((n * n) * 3 + 1) := by
  simp [Constraint]

theorem var_card (n : ℕ) :
    Fintype.card (Variable n) = n * n + n * n := by
  simp [Variable]

/-- Four column/row quota inequalities per source index. -/
theorem quotaRow_index (n : ℕ)
    (i : Fin n) (t : Fin 4) :
    ((rowEquiv n) (.inl (i, t))).val =
      i.val * 4 + t.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    finProdFinEquiv] <;> ring

/-- Three local support/distance rows per matrix entry. -/
theorem localRow_index (n : ℕ)
    (i g : Fin n) (t : Fin 3) :
    ((rowEquiv n) (.inr (.inl ((i, g), t)))).val =
      n * 4 + (i.val * n + g.val) * 3 + t.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    finProdFinEquiv, Fin.val_natAdd] <;> ring

/-- The distance-budget row is last. -/
theorem distanceRow_index (n : ℕ) :
    ((rowEquiv n) (.inr (.inr ()))).val =
      n * 4 + (n * n) * 3 := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    Fin.val_natAdd]

/-- Corrected entries occupy the first row-major variable bank. -/
theorem correctedVar_index (n : ℕ)
    (i g : Fin n) :
    ((varEquiv n) (.inl (i, g))).val =
      i.val * n + g.val := by
  simp [varEquiv, varOrder, finSumFinEquiv,
    finProdFinEquiv] <;> ring

/-- Distance slacks occupy the second row-major variable bank. -/
theorem slackVar_index (n : ℕ)
    (i g : Fin n) :
    ((varEquiv n) (.inr (i, g))).val =
      n * n + i.val * n + g.val := by
  simp [varEquiv, varOrder, finSumFinEquiv,
    finProdFinEquiv, Fin.val_natAdd] <;> ring

/-- The physical indices retain the program's semantic coefficient,
right side, and zero objective. -/
theorem physical_entries {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) (v : Variable n) :
    (program allowed Y budget).A
      ((rowEquiv n) r) ((varEquiv n) v) =
        matrix allowed r v ∧
    (program allowed Y budget).b ((rowEquiv n) r) =
      bound Y budget r ∧
    (program allowed Y budget).c ((varEquiv n) v) = 0 := by
  constructor
  · simp [program]
  constructor <;> simp [program]

end SupportCorrectionLP
end FairDivision.FE.Hardness
