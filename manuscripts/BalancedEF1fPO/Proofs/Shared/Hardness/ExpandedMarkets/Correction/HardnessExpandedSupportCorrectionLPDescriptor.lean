import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPIndex
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxNumericCoefficient
import Mathlib.Tactic

/-!
# Numeric descriptors for the source correction LP

The correction LP has only literal matrix coefficients.  Its right side
is a literal, a signed entry of the first LP's completed matrix, or the
single rational distance budget.  The completed matrix is stored in
row-major order, followed by the budget.  This descriptor is the typed
specification for the fixed physical flat-array writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.FE
open FairDivision.Finite

/-- The rational data read by the correction-LP writer. -/
def sourceBank {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) : List ℚ :=
  List.ofFn (fun t : Fin (n * n) =>
    let ig := finProdFinEquiv.symm t
    Y ig.1 ig.2) ++ [budget]

theorem sourceBank_length {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) :
    (sourceBank Y budget).length = n * n + 1 := by
  simp [sourceBank]

theorem sourceBank_entry {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (i g : Fin n) :
    (sourceBank Y budget).getD (i.val * n + g.val) 0 =
      Y i g := by
  have hindex : (finProdFinEquiv (i, g)).val =
      i.val * n + g.val := by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [← hindex]
  unfold sourceBank
  rw [List.getD_append _ _ 0 _
    (by simpa using (finProdFinEquiv (i, g)).isLt)]
  rw [List.getD_eq_getElem _ 0
    (by simpa using (finProdFinEquiv (i, g)).isLt)]
  simpa only [List.getElem_ofFn] using
    congrArg (fun ig : Fin n × Fin n => Y ig.1 ig.2)
      (finProdFinEquiv.symm_apply_apply (i, g))

theorem sourceBank_budget {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) :
    (sourceBank Y budget).getD (n * n) 0 = budget := by
  simp [sourceBank, List.getD_eq_getElem?_getD,
    List.getElem_append_right]

/-- A correction matrix entry has one of the three literal values. -/
def matrixCode {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (r : Constraint n) (v : Variable n) :
    ComparisonLaxNumericCode :=
  match r, v with
  | .inl (k, t), .inl (i, g) =>
      if t.val = 0 then
        if g = k then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
      else if t.val = 1 then
        if g = k then ⟨2, 0, 0⟩ else ⟨0, 0, 0⟩
      else if t.val = 2 then
        if i = k then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
      else if i = k then ⟨2, 0, 0⟩ else ⟨0, 0, 0⟩
  | .inl _, .inr _ => ⟨0, 0, 0⟩
  | .inr (.inl ((a, b), t)), .inl (i, g) =>
      if i = a ∧ g = b then
        if t.val = 0 then
          if allowed a b then ⟨0, 0, 0⟩
          else ⟨1, 0, 0⟩
        else if t.val = 1 then ⟨1, 0, 0⟩
        else ⟨2, 0, 0⟩
      else ⟨0, 0, 0⟩
  | .inr (.inl ((a, b), t)), .inr (i, g) =>
      if i = a ∧ g = b ∧ t.val ≠ 0 then
        ⟨2, 0, 0⟩ else ⟨0, 0, 0⟩
  | .inr (.inr _), .inl _ => ⟨0, 0, 0⟩
  | .inr (.inr _), .inr _ => ⟨1, 0, 0⟩

/-- The right side is literal, signed source entry, or budget. -/
def boundCode {n : ℕ} (r : Constraint n) :
    ComparisonLaxNumericCode :=
  match r with
  | .inl (_, t) =>
      if t.val = 0 ∨ t.val = 2 then ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩
  | .inr (.inl ((i, g), t)) =>
      if t.val = 0 then ⟨0, 0, 0⟩
      else ⟨3, i.val * n + g.val, if t.val = 1 then 0 else 1⟩
  | .inr (.inr _) => ⟨3, n * n, 0⟩

/-- The correction LP has zero objective. -/
def objectiveCode {n : ℕ} (_v : Variable n) :
    ComparisonLaxNumericCode := ⟨0, 0, 0⟩

theorem matrixCode_value {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) (v : Variable n) :
    comparisonLaxNumericValue (sourceBank Y budget)
      (matrixCode allowed r v) = matrix allowed r v := by
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      cases v with
      | inl ig =>
          rcases ig with ⟨i, g⟩
          fin_cases t <;> by_cases hg : g = k <;> by_cases hi : i = k <;>
            simp [matrixCode, matrix, zCoefficient,
              comparisonLaxNumericValue, hg, hi]
      | inr ig =>
          simp [matrixCode, matrix, slackCoefficient,
            comparisonLaxNumericValue]
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ab, t⟩
          rcases ab with ⟨a, b⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, g⟩
              by_cases hmatch : i = a ∧ g = b <;>
                by_cases hallowed : allowed a b = true <;> fin_cases t <;>
                simp [matrixCode, matrix, zCoefficient,
                  comparisonLaxNumericValue, hmatch, hallowed]
          | inr ig =>
              rcases ig with ⟨i, g⟩
              by_cases hmatch : i = a ∧ g = b <;> fin_cases t <;>
                simp [matrixCode, matrix, slackCoefficient,
                  comparisonLaxNumericValue, hmatch]
      | inr one =>
          cases v <;>
            simp [matrixCode, matrix, zCoefficient,
              slackCoefficient, comparisonLaxNumericValue]

theorem boundCode_value {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (r : Constraint n) :
    comparisonLaxNumericValue (sourceBank Y budget)
      (boundCode r) = bound Y budget r := by
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      fin_cases t <;> simp [boundCode, bound, comparisonLaxNumericValue]
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ig, t⟩
          rcases ig with ⟨i, g⟩
          fin_cases t
          · simp [boundCode, bound, comparisonLaxNumericValue]
          · change (sourceBank Y budget).getD (i.val * n + g.val) 0 = Y i g
            exact sourceBank_entry Y budget i g
          · change -(sourceBank Y budget).getD (i.val * n + g.val) 0 = -Y i g
            exact congrArg (fun q : ℚ => -q) (sourceBank_entry Y budget i g)
      | inr one =>
          change (sourceBank Y budget).getD (n * n) 0 = budget
          exact sourceBank_budget Y budget

theorem objectiveCode_value {n : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (v : Variable n) :
    comparisonLaxNumericValue (sourceBank Y budget)
      (objectiveCode v) = (0 : ℚ) := by
  simp [objectiveCode, comparisonLaxNumericValue]

end SupportCorrectionLP
end FairDivision.FE.Hardness
