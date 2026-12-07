import ArithmeticPrograms.LinearProgramming.LaxNumericCoefficientCode
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatEntryMeaning
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoBankCoefficientRAM
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamRecoverySelector
import Mathlib.Tactic

/-!
# Numeric bank code for every comparison-face LP coefficient

The physical source bank contains the ordinary row-major valuation
table followed by the box radius.  The seven typed coefficient forms
collapse to three literal tags and one signed bank tag.  Thus an LP
matrix entry requires only a bounded index lookup and optional sign
flip; all arithmetic on the valuations happened before this writer.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Valuations in row-major order, followed by one radius cell. -/
def comparisonLaxSourceBank {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (R : ℚ) : List ℚ :=
  List.ofFn (fixedAgentFlatRationalValues w) ++ [R]

theorem comparisonLaxSourceBank_length
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    (comparisonLaxSourceBank w R).length = n * m + 1 := by
  simp [comparisonLaxSourceBank]

theorem comparisonLaxSourceBank_valuation
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ)
    (i : Fin n) (g : Fin m) :
    let index := (finProdFinEquiv (i, g)).val
    (h : index < (comparisonLaxSourceBank w R).length) →
      (comparisonLaxSourceBank w R)[index] = w i g := by
  intro index h
  have hi : index < n * m :=
    (finProdFinEquiv (i, g)).isLt
  dsimp only [comparisonLaxSourceBank] at h
  change (List.ofFn (fixedAgentFlatRationalValues w) ++ [R])[index]'h = w i g
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hi)]
  simp only [List.getElem_ofFn]
  change fixedAgentFlatRationalValues w (finProdFinEquiv (i, g)) = w i g
  simp only [fixedAgentFlatRationalValues, Equiv.symm_apply_apply]

theorem comparisonLaxSourceBank_radius
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ) :
    (h : n * m < (comparisonLaxSourceBank w R).length) →
      (comparisonLaxSourceBank w R)[n * m] = R := by
  intro h
  dsimp only [comparisonLaxSourceBank] at h
  change (List.ofFn (fixedAgentFlatRationalValues w) ++ [R])[n * m]'h = R
  rw [List.getElem_append_right (by simp)]
  simp

def comparisonLaxNumericCode {n m : ℕ} :
    ComparisonLaxCoefficient n m → ComparisonLaxNumericCode
  | .zero => ⟨0, 0, 0⟩
  | .one => ⟨1, 0, 0⟩
  | .negativeOne => ⟨2, 0, 0⟩
  | .valuation i g =>
      ⟨3, (finProdFinEquiv (i, g)).val, 0⟩
  | .negativeValuation i g =>
      ⟨3, (finProdFinEquiv (i, g)).val, 1⟩
  | .radius => ⟨3, n * m, 0⟩
  | .negativeRadius => ⟨3, n * m, 1⟩

/-- Every possible nonliteral bank index is in the represented bank. -/
theorem comparisonLaxNumericCode_bounds
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ)
    (code : ComparisonLaxCoefficient n m) :
    (comparisonLaxNumericCode code).kind ≤ 3 ∧
    ((comparisonLaxNumericCode code).kind = 3 →
      (comparisonLaxNumericCode code).negative ≤ 1 ∧
      (comparisonLaxNumericCode code).bankIndex <
        (comparisonLaxSourceBank w R).length) := by
  cases code with
  | zero => simp [comparisonLaxNumericCode]
  | one => simp [comparisonLaxNumericCode]
  | negativeOne => simp [comparisonLaxNumericCode]
  | valuation i g =>
      constructor
      · change 3 ≤ 3
        decide
      · intro _
        constructor
        · change 0 ≤ 1
          decide
        · change (finProdFinEquiv (i, g)).val <
            (comparisonLaxSourceBank w R).length
          rw [comparisonLaxSourceBank_length]
          exact (finProdFinEquiv (i, g)).isLt.trans (Nat.lt_succ_self _)
  | negativeValuation i g =>
      constructor
      · change 3 ≤ 3
        decide
      · intro _
        constructor
        · change 1 ≤ 1
          decide
        · change (finProdFinEquiv (i, g)).val <
            (comparisonLaxSourceBank w R).length
          rw [comparisonLaxSourceBank_length]
          exact (finProdFinEquiv (i, g)).isLt.trans (Nat.lt_succ_self _)
  | radius =>
      simp [comparisonLaxNumericCode,
        comparisonLaxSourceBank_length]
  | negativeRadius =>
      simp [comparisonLaxNumericCode,
        comparisonLaxSourceBank_length]

/-- The numeric tag is semantically identical to the typed LP datum. -/
theorem comparisonLaxNumericCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ) (R : ℚ)
    (code : ComparisonLaxCoefficient n m) :
    comparisonLaxNumericValue (comparisonLaxSourceBank w R)
      (comparisonLaxNumericCode code) = code.value w R := by
  cases code with
  | zero => rfl
  | one => rfl
  | negativeOne => rfl
  | valuation i g =>
      have hi : (finProdFinEquiv (i, g)).val <
          (comparisonLaxSourceBank w R).length := by
        rw [comparisonLaxSourceBank_length]
        exact (finProdFinEquiv (i, g)).isLt.trans (Nat.lt_succ_self _)
      have hGet : (comparisonLaxSourceBank w R).getD
          (finProdFinEquiv (i, g)).val 0 = w i g :=
        (List.getD_eq_getElem _ 0 hi).trans
          (comparisonLaxSourceBank_valuation w R i g hi)
      change (comparisonLaxSourceBank w R).getD
        (finProdFinEquiv (i, g)).val 0 = w i g
      exact hGet
  | negativeValuation i g =>
      have hi : (finProdFinEquiv (i, g)).val <
          (comparisonLaxSourceBank w R).length := by
        rw [comparisonLaxSourceBank_length]
        exact (finProdFinEquiv (i, g)).isLt.trans (Nat.lt_succ_self _)
      have hGet : (comparisonLaxSourceBank w R).getD
          (finProdFinEquiv (i, g)).val 0 = w i g :=
        (List.getD_eq_getElem _ 0 hi).trans
          (comparisonLaxSourceBank_valuation w R i g hi)
      change -(comparisonLaxSourceBank w R).getD
        (finProdFinEquiv (i, g)).val 0 = -(w i g)
      exact congrArg (fun q : ℚ => -q) hGet
  | radius =>
      have hi : n * m < (comparisonLaxSourceBank w R).length := by
        rw [comparisonLaxSourceBank_length]
        exact Nat.lt_succ_self _
      have hGet : (comparisonLaxSourceBank w R).getD (n * m) 0 = R :=
        (List.getD_eq_getElem _ 0 hi).trans
          (comparisonLaxSourceBank_radius w R hi)
      change (comparisonLaxSourceBank w R).getD (n * m) 0 = R
      exact hGet
  | negativeRadius =>
      have hi : n * m < (comparisonLaxSourceBank w R).length := by
        rw [comparisonLaxSourceBank_length]
        exact Nat.lt_succ_self _
      have hGet : (comparisonLaxSourceBank w R).getD (n * m) 0 = R :=
        (List.getD_eq_getElem _ 0 hi).trans
          (comparisonLaxSourceBank_radius w R hi)
      change -(comparisonLaxSourceBank w R).getD (n * m) 0 = -R
      exact congrArg (fun q : ℚ => -q) hGet

/-- The numeric selector's exact intended value at one flat LP slot. -/
def comparisonLaxFlatNumericCode
    {n m : ℕ} (anchor : Fin n)
    (k : ℕ) (s : Fin k → Ordering)
    (t : Fin (comparisonLaxEntryCount n m anchor)) :
    ComparisonLaxNumericCode :=
  comparisonLaxNumericCode
    (comparisonLaxFlatCoefficientCode anchor k s t)

theorem comparisonLaxFlatNumericCode_value
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (t : Fin (comparisonLaxEntryCount n m anchor)) :
    comparisonLaxNumericValue (comparisonLaxSourceBank w R)
      (comparisonLaxFlatNumericCode anchor k s t) =
        (comparisonLaxFlatData w anchor R k s)[t.val]'
          (by rw [comparisonLaxFlatData_length]; exact t.isLt) := by
  exact (comparisonLaxNumericCode_value w R
    (comparisonLaxFlatCoefficientCode anchor k s t)).trans
      (comparisonLaxFlatCoefficientCode_value w anchor R k s t)

end FairDivision.FE
