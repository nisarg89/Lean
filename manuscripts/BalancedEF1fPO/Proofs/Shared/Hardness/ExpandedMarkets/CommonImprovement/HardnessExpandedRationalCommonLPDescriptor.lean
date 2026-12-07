import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPIndex
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxNumericCoefficient
import Mathlib.Tactic

/-!
# Four-way rational descriptor for each common-gain LP datum

The flat common-LP array uses literal zero, one, minus one, or one
signed read from a rational bank.  The bank holds the copied valuation
matrix in row-major order followed by the incumbent utility of each
buyer.  This matches the shared costed FE literal/bank selector.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.FE

/-- Valuation entries followed by incumbent buyer utilities. -/
def sourceBank {A : ℕ}
    (w x : Fin A → Fin A → ℚ) : List ℚ :=
  List.ofFn (fun t : Fin (A * A) =>
    let ig := finProdFinEquiv.symm t
    w ig.1 ig.2) ++
  List.ofFn (fun i : Fin A => ownUtility w x i)

theorem sourceBank_length {A : ℕ}
    (w x : Fin A → Fin A → ℚ) :
    (sourceBank w x).length = A * A + A := by
  simp [sourceBank]

theorem sourceBank_value {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (i g : Fin A) :
    (sourceBank w x).getD
      (i.val * A + g.val) 0 = w i g := by
  have hindex : (finProdFinEquiv (i, g)).val =
      i.val * A + g.val := by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [← hindex]
  unfold sourceBank
  rw [List.getD_append _ _ 0 _
    (by simpa using (finProdFinEquiv (i, g)).isLt)]
  rw [List.getD_eq_getElem _ 0
    (by simpa using (finProdFinEquiv (i, g)).isLt)]
  simpa only [List.getElem_ofFn] using
    congrArg (fun ig : Fin A × Fin A => w ig.1 ig.2)
      (finProdFinEquiv.symm_apply_apply (i, g))

theorem sourceBank_utility {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (i : Fin A) :
    (sourceBank w x).getD (A * A + i.val) 0 =
      ownUtility w x i := by
  simp [sourceBank, List.getD_eq_getElem?_getD,
    List.getElem_append_right, i.isLt]

/-- One literal or signed-bank code for a common-LP matrix entry. -/
def matrixCode {A : ℕ}
    (r : CommonLPRow A) (v : CommonLPVar A) :
    ComparisonLaxNumericCode :=
  match r, v with
  | .inl (.inl i), .inl (j, _) =>
      if i = j then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
  | .inl (.inr g), .inl (_, h) =>
      if g = h then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
  | .inr i, .inl (j, g) =>
      if i = j then
        ⟨3, i.val * A + g.val, 1⟩
      else ⟨0, 0, 0⟩
  | .inr _, .inr true => ⟨1, 0, 0⟩
  | .inr _, .inr false => ⟨2, 0, 0⟩
  | .inl _, .inr _ => ⟨0, 0, 0⟩

/-- One code for a common-LP right side. -/
def boundCode {A : ℕ}
    (r : CommonLPRow A) :
    ComparisonLaxNumericCode :=
  match r with
  | .inl _ => ⟨1, 0, 0⟩
  | .inr i => ⟨3, A * A + i.val, 1⟩

/-- One code for a common-LP objective entry. -/
def objectiveCode {A : ℕ}
    (v : CommonLPVar A) :
    ComparisonLaxNumericCode :=
  match v with
  | .inl _ => ⟨0, 0, 0⟩
  | .inr true => ⟨1, 0, 0⟩
  | .inr false => ⟨2, 0, 0⟩

/-- The shared FE code interpreter gives the exact matrix datum. -/
theorem matrixCode_value {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    comparisonLaxNumericValue (sourceBank w x)
      (matrixCode r v) = coefficient w r v := by
  cases r with
  | inl row =>
      cases row with
      | inl i =>
          cases v with
          | inl jg =>
              rcases jg with ⟨j, g⟩
              by_cases h : i = j <;>
                simp [matrixCode, coefficient,
                  comparisonLaxNumericValue, h]
          | inr flag =>
              simp [matrixCode, coefficient,
                comparisonLaxNumericValue]
      | inr g =>
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              by_cases hgh : g = h <;>
                simp [matrixCode, coefficient,
                  comparisonLaxNumericValue, hgh]
          | inr flag =>
              simp [matrixCode, coefficient,
                comparisonLaxNumericValue]
  | inr i =>
      cases v with
      | inl jg =>
          rcases jg with ⟨j, g⟩
          by_cases h : i = j
          · subst j
            simp only [matrixCode, coefficient, if_pos rfl]
            change -(sourceBank w x).getD (i.val * A + g.val) 0 =
              -(w i g)
            exact congrArg (fun q : ℚ => -q) (sourceBank_value w x i g)
          · simp [matrixCode, coefficient,
              comparisonLaxNumericValue, h]
      | inr flag =>
          cases flag <;>
            simp [matrixCode, coefficient,
              comparisonLaxNumericValue]

/-- The same code interpreter gives the exact bound and objective. -/
theorem boundCode_value {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) :
    comparisonLaxNumericValue (sourceBank w x)
      (boundCode r) = bound w x r := by
  cases r with
  | inl row =>
      simp [boundCode, bound, comparisonLaxNumericValue]
  | inr i =>
      change -(sourceBank w x).getD (A * A + i.val) 0 =
        -(ownUtility w x i)
      exact congrArg (fun q : ℚ => -q) (sourceBank_utility w x i)

theorem objectiveCode_value {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (v : CommonLPVar A) :
    comparisonLaxNumericValue (sourceBank w x)
      (objectiveCode v) = objective v := by
  cases v with
  | inl ig =>
      simp [objectiveCode, objective,
        comparisonLaxNumericValue]
  | inr flag =>
      cases flag <;>
        simp [objectiveCode, objective,
          comparisonLaxNumericValue]

end RationalCommonLP
end FairDivision.FE.Hardness
