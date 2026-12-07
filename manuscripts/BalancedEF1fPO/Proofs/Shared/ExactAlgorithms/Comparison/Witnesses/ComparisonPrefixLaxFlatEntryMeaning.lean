import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxCoefficientCode
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum
import Mathlib.Tactic

/-!
# Typed coefficient descriptor equals the actual Lax datum

This is the semantic boundary for the future physical classifier:
the seven-form code at each flat position evaluates to exactly the
row-major rational read by `writeProgramFromFlatArrayDynamic`.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A proof-clean equation for the imported dependent selector. The explicit
bounds below prevent admitted bound subterms in isolated dependency headers
from being copied by simplification into this owner's proof terms. -/
private theorem comparisonLaxFlatCoefficientCode_clean
    {n m : ℕ} (anchor : Fin n)
    (k : ℕ) (s : Fin k → Ordering)
    (t : Fin (comparisonLaxEntryCount n m anchor)) :
    comparisonLaxFlatCoefficientCode anchor k s t =
      if hA : t.val < comparisonLaxRows n m anchor *
          comparisonLaxColumns n anchor then
        comparisonLaxMatrixCoefficientCode anchor
          (comparisonPrefixPartialSign k s)
          ((comparisonLaxRowCode n m anchor).symm
            ((⟨t.val, hA⟩ : Fin
              (comparisonLaxRows n m anchor *
                comparisonLaxColumns n anchor)).divNat))
          ((comparisonLaxVarCode n anchor).symm
            ((⟨t.val, hA⟩ : Fin
              (comparisonLaxRows n m anchor *
                comparisonLaxColumns n anchor)).modNat))
      else if hb : t.val <
          comparisonLaxRows n m anchor * comparisonLaxColumns n anchor +
            comparisonLaxRows n m anchor then
        comparisonLaxRhsCoefficientCode anchor
          ((comparisonLaxRowCode n m anchor).symm
            ⟨t.val - comparisonLaxRows n m anchor *
              comparisonLaxColumns n anchor, by
              change t.val - comparisonLaxRows n m anchor *
                comparisonLaxColumns n anchor < comparisonLaxRows n m anchor
              omega⟩)
      else
        comparisonLaxCostCoefficientCode
          ((comparisonLaxVarCode n anchor).symm
            ⟨t.val - (comparisonLaxRows n m anchor *
              comparisonLaxColumns n anchor + comparisonLaxRows n m anchor), by
              have ht := t.isLt
              change t.val <
                comparisonLaxRows n m anchor * comparisonLaxColumns n anchor +
                  comparisonLaxRows n m anchor + comparisonLaxColumns n anchor at ht
              change t.val - (comparisonLaxRows n m anchor *
                comparisonLaxColumns n anchor + comparisonLaxRows n m anchor) <
                  comparisonLaxColumns n anchor
              omega⟩) := by
  exact Eq.refl (comparisonLaxFlatCoefficientCode anchor k s t)

/-- The same proof-clean unfolding boundary for the generic flat LP datum. -/
private theorem flatProgramDatum_clean {r s : ℕ}
    (P : Lax109476.LinearProgram.Program ℚ r s)
    (i : Fin (r * s + r + s)) :
    flatProgramDatum P i =
      if hA : i.val < r * s then
        P.A ((⟨i.val, hA⟩ : Fin (r * s)).divNat)
          ((⟨i.val, hA⟩ : Fin (r * s)).modNat)
      else if hb : i.val < r * s + r then
        P.b ⟨i.val - r * s, by omega⟩
      else
        P.c ⟨i.val - (r * s + r), by
          have hi := i.isLt
          omega⟩ := by
  exact Eq.refl (flatProgramDatum P i)


/-- The RHS code matches the negated Lax row right-hand side. -/
theorem comparisonLaxRhsCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (row : ComparisonLaxSplitRow n m anchor) :
    (comparisonLaxRhsCoefficientCode anchor row).value w R =
      -comparisonLaxSplitRhs anchor R row := by
  cases row with
  | inl original =>
      cases original with
      | inl base =>
          cases base with
          | inl i =>
              simp [comparisonLaxRhsCoefficientCode,
                ComparisonLaxCoefficient.value,
                comparisonLaxSplitRhs, comparisonMarginRhs]
          | inr flag =>
              cases flag <;>
                simp [comparisonLaxRhsCoefficientCode,
                  ComparisonLaxCoefficient.value,
                  comparisonLaxSplitRhs, comparisonMarginRhs]
      | inr pair =>
          simp [comparisonLaxRhsCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitRhs, comparisonMarginRhs]
  | inr box =>
      rcases box with ⟨col, upper⟩
      cases upper <;> cases col with
      | inl base =>
          cases base <;>
            simp [comparisonLaxRhsCoefficientCode,
              ComparisonLaxCoefficient.value,
              comparisonLaxSplitRhs,
              comparisonMarginLower,
              comparisonMarginUpper]
      | inr u =>
          simp [comparisonLaxRhsCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitRhs,
            comparisonMarginLower,
            comparisonMarginUpper]

/-- The objective code matches the negated minimization cost. -/
theorem comparisonLaxCostCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (col : ComparisonLaxSplitVar n anchor) :
    (comparisonLaxCostCoefficientCode (n := n) (m := m)
      (anchor := anchor) col).value w R =
      -comparisonLaxSplitMinCost col := by
  cases col with
  | inl base =>
      cases base with
      | inl c =>
          simp [comparisonLaxCostCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitMinCost]
      | inr u =>
          simp [comparisonLaxCostCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitMinCost]
  | inr base =>
      cases base with
      | inl c =>
          simp [comparisonLaxCostCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitMinCost]
      | inr u =>
          simp [comparisonLaxCostCoefficientCode,
            ComparisonLaxCoefficient.value,
            comparisonLaxSplitMinCost]

set_option backward.isDefEq.respectTransparency false in
/-- Every physical flat-array index has its exact descriptor value.
The proof is by the three literal segments of the published LP format. -/
theorem comparisonLaxFlatCoefficientCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (t : Fin (comparisonLaxEntryCount n m anchor)) :
    (comparisonLaxFlatCoefficientCode anchor k s t).value w R =
      (comparisonLaxFlatData w anchor R k s)[t.val]'
        (by rw [comparisonLaxFlatData_length]; exact t.isLt) := by
  let rows := comparisonLaxRows n m anchor
  let cols := comparisonLaxColumns n anchor
  let P := comparisonPrefixLaxProgram w anchor R k s
  have hLength :
      (comparisonLaxFlatData w anchor R k s).length =
        comparisonLaxEntryCount n m anchor :=
    comparisonLaxFlatData_length w anchor R k s
  let index : Fin (rows * cols + rows + cols) :=
    ⟨t.val, by simpa [rows, cols,
      comparisonLaxEntryCount] using t.isLt⟩
  have hDatum :
      (comparisonLaxFlatData w anchor R k s)[t.val]'(by
        rw [hLength]
        exact t.isLt) = flatProgramDatum P index := by
    have h := flatProgramData_getD_eq_datum P index
    change (comparisonLaxFlatData w anchor R k s).getD t.val 0 =
      flatProgramDatum P index at h
    rw [List.getD_eq_getElem _ 0 (by
      rw [hLength]
      exact t.isLt)] at h
    exact h
  rw [hDatum]
  -- Rewrite only proved, proof-clean equations before normalizing dimensions.
  rw [comparisonLaxFlatCoefficientCode_clean, flatProgramDatum_clean]
  dsimp only [index, P, comparisonPrefixLaxProgram, LaxFiniteLP.toLaxProgram,
    comparisonLaxRows, comparisonLaxColumns]
  by_cases hA : t.val <
      Fintype.card (ComparisonLaxSplitRow n m anchor) *
        Fintype.card (ComparisonLaxSplitVar n anchor)
  · simp only [dif_pos hA]
    exact comparisonLaxMatrixCoefficientCode_value
      w anchor R (comparisonPrefixPartialSign k s)
      ((comparisonLaxRowCode n m anchor).symm
        ((⟨t.val, hA⟩ : Fin
          (Fintype.card (ComparisonLaxSplitRow n m anchor) *
            Fintype.card (ComparisonLaxSplitVar n anchor))).divNat))
      ((comparisonLaxVarCode n anchor).symm
        ((⟨t.val, hA⟩ : Fin
          (Fintype.card (ComparisonLaxSplitRow n m anchor) *
            Fintype.card (ComparisonLaxSplitVar n anchor))).modNat))
  · by_cases hb : t.val <
        Fintype.card (ComparisonLaxSplitRow n m anchor) *
          Fintype.card (ComparisonLaxSplitVar n anchor) +
            Fintype.card (ComparisonLaxSplitRow n m anchor)
    · simp only [dif_neg hA, dif_pos hb]
      exact comparisonLaxRhsCoefficientCode_value w anchor R
        ((comparisonLaxRowCode n m anchor).symm
          ⟨t.val -
            Fintype.card (ComparisonLaxSplitRow n m anchor) *
              Fintype.card (ComparisonLaxSplitVar n anchor), by omega⟩)
    · simp only [dif_neg hA, dif_neg hb]
      exact comparisonLaxCostCoefficientCode_value w anchor R
        ((comparisonLaxVarCode n anchor).symm
          ⟨t.val -
            (Fintype.card (ComparisonLaxSplitRow n m anchor) *
              Fintype.card (ComparisonLaxSplitVar n anchor) +
                Fintype.card (ComparisonLaxSplitRow n m anchor)), by
            have ht := t.isLt
            change t.val <
              Fintype.card (ComparisonLaxSplitRow n m anchor) *
                Fintype.card (ComparisonLaxSplitVar n anchor) +
                  Fintype.card (ComparisonLaxSplitRow n m anchor) +
                    Fintype.card (ComparisonLaxSplitVar n anchor) at ht
            omega⟩)

end FairDivision.FE
