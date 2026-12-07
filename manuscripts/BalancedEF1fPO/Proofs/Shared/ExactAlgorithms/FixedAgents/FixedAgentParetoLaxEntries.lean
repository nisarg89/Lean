import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxQueryWriter
import Mathlib.Tactic

/-!
# Finite cases for the physical Pareto LP coefficient producer

The LP matrix, right-hand side and objective are split into the
constant, valuation, candidate-utility and total-utility cases that a
single RAM entry selector must implement. The cases are deliberately
independent of the noncomputable finite-index adapter.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A source descriptor for one exact Pareto LP datum. The Boolean on
the nonconstant cases requests a sign flip. -/
inductive RationalParetoEntry (n m : ℕ) where
  | literal : ℚ → RationalParetoEntry n m
  | valuation : Fin n → Fin m → Bool → RationalParetoEntry n m
  | candidate : Fin n → Bool → RationalParetoEntry n m
  | total : Bool → RationalParetoEntry n m

def RationalParetoEntry.value {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    RationalParetoEntry n m → ℚ
  | .literal q => q
  | .valuation i g negative =>
      if negative then -(v i g) else v i g
  | .candidate i negative =>
      if negative then -(rationalCandidateValue v A i)
      else rationalCandidateValue v A i
  | .total negative =>
      if negative then
        -(∑ i : Fin n, rationalCandidateValue v A i)
      else ∑ i : Fin n, rationalCandidateValue v A i

/-- The Lax-form matrix entry at a typed row and column. -/
def rationalParetoLaxMatrixEntry {n m : ℕ} :
    RationalParetoBoxRow n m →
    RationalParetoColumn n m → RationalParetoEntry n m
  | .inl (.inl (g, upper)), .inl (_, h) =>
      .literal (if h = g then (if upper then 1 else -1) else 0)
  | .inl (.inr (.inl (i, upper))), .inl (j, _) =>
      .literal (if j = i then (if upper then 1 else -1) else 0)
  | .inl (.inr (.inr (.inl i))), .inl (j, g) =>
      if j = i then .valuation i g true else .literal 0
  | .inl (.inr (.inr (.inr ()))), .inl (j, g) =>
      .valuation j g true
  | .inl (.inr (.inr (.inr ()))), .inr () => .literal 1
  | .inr upper, col => .literal (if col = upper then 1 else 0)
  | _, .inr () => .literal 0

/-- The Lax-form right-hand side entry at a typed row. -/
def rationalParetoLaxRhsEntry {n m : ℕ} :
    RationalParetoBoxRow n m → RationalParetoEntry n m
  | .inl (.inl (_, upper)) => .literal (if upper then 1 else -1)
  | .inl (.inr (.inl (_, upper))) =>
      .literal (if upper then ((m / n : ℕ) : ℚ) + 1
        else -((m / n : ℕ) : ℚ))
  | .inl (.inr (.inr (.inl i))) => .candidate i true
  | .inl (.inr (.inr (.inr ()))) => .total true
  | .inr _ => .literal 1

/-- The Lax objective is one at the gain-margin coordinate. -/
def rationalParetoLaxCostEntry {n m : ℕ} :
    RationalParetoColumn n m → RationalParetoEntry n m
  | .inl _ => .literal 0
  | .inr () => .literal 1

theorem rationalParetoLaxMatrixEntry_value
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (row : RationalParetoBoxRow n m)
    (col : RationalParetoColumn n m) :
    (rationalParetoLaxMatrixEntry row col).value v A =
      (rationalParetoLaxProgram v A).A
        (rationalParetoBoxRowCode n m row)
        (rationalParetoColumnCode n m col) := by
  simp only [rationalParetoLaxProgram, LaxFiniteLP.toLaxProgram,
    Equiv.symm_apply_apply]
  cases row with
  | inl original =>
      cases original with
      | inl item =>
          rcases item with ⟨g, upper⟩
          cases col with
          | inl pair =>
              rcases pair with ⟨j, h⟩
              by_cases hh : h = g <;> cases upper <;>
                simp [rationalParetoLaxMatrixEntry,
                  RationalParetoEntry.value,
                  rationalParetoBoxMatrix,
                  rationalParetoMatrix, hh]
          | inr u =>
              cases u
              simp [rationalParetoLaxMatrixEntry,
                RationalParetoEntry.value, rationalParetoBoxMatrix,
                rationalParetoMatrix]
      | inr agent =>
          cases agent with
          | inl quota =>
              rcases quota with ⟨i, upper⟩
              cases col with
              | inl pair =>
                  rcases pair with ⟨j, g⟩
                  by_cases hj : j = i <;> cases upper <;>
                    simp [rationalParetoLaxMatrixEntry,
                      RationalParetoEntry.value,
                      rationalParetoBoxMatrix,
                      rationalParetoMatrix, hj]
              | inr u =>
                  cases u
                  simp [rationalParetoLaxMatrixEntry,
                    RationalParetoEntry.value, rationalParetoBoxMatrix,
                    rationalParetoMatrix]
          | inr utility =>
              cases utility with
              | inl i =>
                  cases col with
                  | inl pair =>
                      rcases pair with ⟨j, g⟩
                      by_cases hj : j = i <;>
                        simp [rationalParetoLaxMatrixEntry,
                          RationalParetoEntry.value,
                          rationalParetoBoxMatrix,
                          rationalParetoMatrix, hj]
                  | inr u =>
                      cases u
                      simp [rationalParetoLaxMatrixEntry,
                        RationalParetoEntry.value, rationalParetoBoxMatrix,
                        rationalParetoMatrix]
              | inr u =>
                  cases u
                  cases col with
                  | inl pair =>
                      rcases pair with ⟨j, g⟩
                      simp [rationalParetoLaxMatrixEntry,
                        RationalParetoEntry.value,
                        rationalParetoBoxMatrix,
                        rationalParetoMatrix]
                  | inr u =>
                      cases u
                      simp [rationalParetoLaxMatrixEntry,
                        RationalParetoEntry.value,
                        rationalParetoBoxMatrix,
                        rationalParetoMatrix]
  | inr upper =>
      by_cases hc : col = upper <;>
        simp [rationalParetoLaxMatrixEntry,
          RationalParetoEntry.value,
          rationalParetoBoxMatrix, hc]

theorem rationalParetoLaxRhsEntry_value
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (row : RationalParetoBoxRow n m) :
    (rationalParetoLaxRhsEntry row).value v A =
      (rationalParetoLaxProgram v A).b
        (rationalParetoBoxRowCode n m row) := by
  simp only [rationalParetoLaxProgram, LaxFiniteLP.toLaxProgram,
    Equiv.symm_apply_apply]
  cases row with
  | inl original =>
      cases original with
      | inl item =>
          rcases item with ⟨g, upper⟩
          cases upper <;>
            simp [rationalParetoLaxRhsEntry,
              RationalParetoEntry.value,
              rationalParetoBoxRhs, rationalParetoRhs]
      | inr agent =>
          cases agent with
          | inl quota =>
              rcases quota with ⟨i, upper⟩
              cases upper <;>
                simp [rationalParetoLaxRhsEntry,
                  RationalParetoEntry.value,
                  rationalParetoBoxRhs, rationalParetoRhs]
          | inr utility =>
              cases utility with
              | inl i =>
                  simp [rationalParetoLaxRhsEntry,
                    RationalParetoEntry.value,
                    rationalParetoBoxRhs, rationalParetoRhs]
              | inr u =>
                  cases u
                  simp [rationalParetoLaxRhsEntry,
                    RationalParetoEntry.value,
                    rationalParetoBoxRhs, rationalParetoRhs]
  | inr upper =>
      simp [rationalParetoLaxRhsEntry,
        RationalParetoEntry.value, rationalParetoBoxRhs]

theorem rationalParetoLaxCostEntry_value
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (col : RationalParetoColumn n m) :
    (rationalParetoLaxCostEntry col).value v A =
      (rationalParetoLaxProgram v A).c
        (rationalParetoColumnCode n m col) := by
  simp only [rationalParetoLaxProgram, LaxFiniteLP.toLaxProgram,
    Equiv.symm_apply_apply]
  cases col with
  | inl pair => simp [rationalParetoLaxCostEntry,
      RationalParetoEntry.value, rationalParetoNegMarginCost]
  | inr u =>
      cases u
      simp [rationalParetoLaxCostEntry, RationalParetoEntry.value,
        rationalParetoNegMarginCost]

end FairDivision.FE
