import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPIndex
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxNumericCoefficient
import Mathlib.Tactic

/-!
# Four-way descriptor for the exact source-column LP

The source bank contains the retained matrix, one source price per
good, one precomputed row expenditure cap per agent, and the total
surplus budget.  Every matrix and right-side datum is a literal or a
signed read from this bank.  The permitted-edge table is Boolean.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.FE
open FairDivision.Finite

/-- The price cap in the row-expenditure constraint. -/
def rowPriceCap {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) (i : Fin n) : ℚ :=
  (∑ g : Fin n, q g * Y i g) +
    M * selectedDeficit Y q

/-- Rational source cells in physical row-major order. -/
def sourceBank {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) : List ℚ :=
  List.ofFn (fun t : Fin (n * n) =>
    let ig := finProdFinEquiv.symm t
    Y ig.1 ig.2) ++
  List.ofFn (fun g : Fin n => q g) ++
  List.ofFn (fun i : Fin n => rowPriceCap Y q M i) ++
  [surplusBudget Y q]

theorem sourceBank_length {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) :
    (sourceBank Y q M).length = n * n + n + n + 1 := by
  simp [sourceBank, Nat.add_assoc]

theorem sourceBank_matrix {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (i g : Fin n) :
    (sourceBank Y q M).getD
      (i.val * n + g.val) 0 = Y i g := by
  have hindex : (finProdFinEquiv (i, g)).val =
      i.val * n + g.val := by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  let t : Fin (n * n) := finProdFinEquiv (i, g)
  rw [← hindex, sourceBank]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using t.isLt)]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using t.isLt)]
  simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem sourceBank_price {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (g : Fin n) :
    (sourceBank Y q M).getD (n * n + g.val) 0 =
      q g := by
  unfold sourceBank
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using g.isLt)]
  rw [List.getD_eq_getElem (List.ofFn q) 0 (by simpa only [List.length_ofFn] using g.isLt)]
  simp only [List.getElem_ofFn, Fin.eta]

theorem sourceBank_rowPrice {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (i : Fin n) :
    (sourceBank Y q M).getD
      (n * n + n + i.val) 0 =
      rowPriceCap Y q M i := by
  unfold sourceBank
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getD_eq_getElem (List.ofFn (rowPriceCap Y q M)) 0
    (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn, Fin.eta]

theorem sourceBank_surplus {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) :
    (sourceBank Y q M).getD
      (n * n + n + n) 0 = surplusBudget Y q := by
  unfold sourceBank
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_ofFn, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- Numeric descriptor of one column-completion matrix datum. -/
def matrixCode {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (r : Constraint n) (v : Variable n) :
    ComparisonLaxNumericCode :=
  match r, v with
  | .inl (.inl (h, sign)), .inl (i, g) =>
      if g = h then
        if sign.val = 0 then ⟨1, 0, 0⟩
        else ⟨2, 0, 0⟩
      else ⟨0, 0, 0⟩
  | .inl (.inr ((a, b), kind)), .inl (i, g) =>
      if i = a ∧ g = b then
        if kind.val = 0 then ⟨2, 0, 0⟩
        else if allowed a b then ⟨0, 0, 0⟩
        else ⟨1, 0, 0⟩
      else ⟨0, 0, 0⟩
  | .inr (.inl (a, kind)), .inl (i, g) =>
      if i = a then
        if kind.val = 0 then ⟨1, 0, 0⟩
        else ⟨3, n * n + g.val, 0⟩
      else ⟨0, 0, 0⟩
  | .inr (.inl (a, kind)), .inr i =>
      if a = i ∧ kind.val = 0 then
        ⟨2, 0, 0⟩ else ⟨0, 0, 0⟩
  | .inr (.inr _), .inr _ => ⟨1, 0, 0⟩
  | _, _ => ⟨0, 0, 0⟩

/-- Numeric descriptor of one right-side datum. -/
def boundCode {n : ℕ} (r : Constraint n) :
    ComparisonLaxNumericCode :=
  match r with
  | .inl (.inl (_, sign)) =>
      if sign.val = 0 then ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩
  | .inl (.inr ((i, g), kind)) =>
      if kind.val = 0 then
        ⟨3, i.val * n + g.val, 1⟩
      else ⟨0, 0, 0⟩
  | .inr (.inl (i, kind)) =>
      if kind.val = 0 then ⟨1, 0, 0⟩
      else ⟨3, n * n + n + i.val, 0⟩
  | .inr (.inr _) =>
      ⟨3, n * n + n + n, 0⟩

/-- Zero objective for the column-completion feasibility LP. -/
def objectiveCode {n : ℕ} (_v : Variable n) :
    ComparisonLaxNumericCode := ⟨0, 0, 0⟩

theorem matrixCode_value {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) (v : Variable n) :
    comparisonLaxNumericValue (sourceBank Y q M)
      (matrixCode allowed r v) =
        matrix allowed q r v := by
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨h, sign⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, g⟩
              by_cases hg : g = h <;> by_cases hs : sign.val = 0 <;>
                simp [matrixCode, matrix, entryCoefficient, comparisonLaxNumericValue, hg, hs]
          | inr i =>
              simp [matrixCode, matrix,
                surplusCoefficient,
                comparisonLaxNumericValue]
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨a, b⟩
          cases v with
          | inl jh =>
              rcases jh with ⟨i, g⟩
              by_cases hEntry : i = a ∧ g = b <;> by_cases hKind : kind.val = 0 <;>
                cases hAllowed : allowed a b <;>
                simp [matrixCode, matrix, entryCoefficient, comparisonLaxNumericValue,
                  hEntry, hKind, hAllowed]
          | inr i =>
              simp [matrixCode, matrix,
                surplusCoefficient,
                comparisonLaxNumericValue]
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨a, kind⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, g⟩
              have hp := sourceBank_price Y q M g
              simp only [List.getD_eq_getElem?_getD] at hp
              by_cases hi : i = a <;> by_cases hKind : kind.val = 0 <;>
                simp [matrixCode, matrix, entryCoefficient, comparisonLaxNumericValue, hi, hKind, hp]
          | inr i =>
              by_cases hi : a = i <;> by_cases hKind : kind = 0 <;>
                simp [matrixCode, matrix, surplusCoefficient, comparisonLaxNumericValue, hi, hKind]
      | inr one =>
          cases v <;>
            simp [matrixCode, matrix,
              entryCoefficient, surplusCoefficient,
              comparisonLaxNumericValue]

theorem boundCode_value {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (r : Constraint n) :
    comparisonLaxNumericValue (sourceBank Y q M)
      (boundCode r) = bound Y q M r := by
  cases r with
  | inl left =>
      cases left with
      | inl col =>
          rcases col with ⟨g, sign⟩
          by_cases hs : sign.val = 0 <;>
            simp [boundCode, bound, comparisonLaxNumericValue, hs]
      | inr entry =>
          rcases entry with ⟨ig, kind⟩
          rcases ig with ⟨i, g⟩
          have hm := sourceBank_matrix Y q M i g
          simp only [List.getD_eq_getElem?_getD] at hm
          by_cases hKind : kind.val = 0 <;>
            simp [boundCode, bound, comparisonLaxNumericValue, hKind, hm]
  | inr right =>
      cases right with
      | inl row =>
          rcases row with ⟨i, kind⟩
          have hr := sourceBank_rowPrice Y q M i
          simp only [List.getD_eq_getElem?_getD, rowPriceCap] at hr
          by_cases hKind : kind.val = 0 <;>
            simp [boundCode, bound, comparisonLaxNumericValue, hKind, hr]
      | inr one =>
          simpa [boundCode, bound, comparisonLaxNumericValue] using sourceBank_surplus Y q M

theorem objectiveCode_value {n : ℕ}
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (v : Variable n) :
    comparisonLaxNumericValue (sourceBank Y q M)
      (objectiveCode v) = (0 : ℚ) := by
  simp [objectiveCode, comparisonLaxNumericValue]

end SourceColumnLP
end FairDivision.FE.Hardness
