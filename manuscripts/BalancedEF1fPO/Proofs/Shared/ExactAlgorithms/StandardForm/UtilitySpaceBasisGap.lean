import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceSemantics
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentPaperDenominator
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The manuscript utility-space LP has the original-basis denominator

Its gain columns are minus the unit vectors in the utility rows, while any
allocation column has one in the normalization row. Consequently, as soon
as the normalization equation is feasible, the equality rows are already
independent. Apply the existing optimal-basic theorem and the original
matrix Cramer bound. There is no Gram replacement of the coefficient bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- One allocation column and the literal gain columns span every equality
right-hand side. This discharges the manuscript's redundant-row step. -/
theorem utilitySpaceMatrix_span_eq_top {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (j₀ : Fin c) :
    Submodule.span ℚ (Set.range ((utilitySpaceMatrix u base).map
      (Int.castRingHom ℚ)).col) = ⊤ := by
  let A := (utilitySpaceMatrix u base).map (Int.castRingHom ℚ)
  change Submodule.span ℚ (Set.range A.col) = ⊤
  rw [←Matrix.range_mulVecLin]
  apply LinearMap.range_eq_top.mpr
  intro b
  let x : Fin (c+n) → ℚ := Fin.addCases
    (fun j : Fin c => if j=j₀ then b (Fin.last n) else 0)
    (fun i : Fin n => ((u j₀ i-base i : ℤ) : ℚ)*b (Fin.last n)-b (Fin.castAdd 1 i))
  refine ⟨x,?_⟩
  change A.mulVec x = b
  funext row
  induction row using Fin.addCases with
  | left i =>
    rw [utilitySpaceMatrix_gain_row]
    simp [x,Finset.sum_ite_eq]
  | right last =>
    have hLast : Fin.natAdd n last = Fin.last n := by
      apply Fin.ext
      have hZero : last.val=0 := by have := last.isLt;omega
      simp [hZero]
    rw [hLast,utilitySpaceMatrix_normalization_row]
    simp [x]

/-- Feasibility of the unit normalization row ensures the allocation
column family is nonempty, including all degenerate dimensions. -/
theorem utilitySpace_columns_pos_of_feasible {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (x : Fin (c+n) → ℚ)
    (hx : StandardFeasible ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) x) : 0<c := by
  have h := congrFun hx.2 (Fin.last n)
  rw [utilitySpaceMatrix_normalization_row] at h
  by_contra hNot
  have hc : c=0 := by omega
  subst c
  have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    apply Fin.ext
    simp
  rw [hlast] at h
  simp [utilitySpaceRhs] at h

/-- This is the paper's exact optimal-basis gain, with coefficient bound
2U+1 and n+1 equality rows. -/
theorem positive_utilitySpace_optimum_gain_ge_paper {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i,|u j i|≤(U : ℤ)) (hbase : ∀ i,|base i|≤(U : ℤ))
    (hex : ∃ y,IsOptimalStandardSolution
      ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost y ∧
      0<standardObjective utilitySpaceCost y) :
    ∃ x,IsOptimalStandardSolution ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost x ∧
      IsBasicStandardSolution ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) x ∧
      1/((n+1).factorial : ℚ)/(2*U+1 : ℚ)^(n+1) ≤ standardObjective utilitySpaceCost x := by
  obtain ⟨y,hy,hyPos⟩ := hex
  have hc := utilitySpace_columns_pos_of_feasible u base y hy.1
  have hSpan := utilitySpaceMatrix_span_eq_top u base ⟨0,hc⟩
  obtain ⟨x,hx,hBasic,hGap⟩ := positive_optimal_standard_gain_ge_basis
    (utilitySpaceMatrix u base) utilitySpaceRhs utilitySpaceCost (2*U+1)
    (by omega) (utilitySpaceMatrix_entry_abs_le u base U hu hbase) hSpan
    utilitySpaceCost_zero_or_one ⟨y,hy,hyPos⟩
  refine ⟨x,hx,hBasic,?_⟩
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    div_mul_eq_div_div] using hGap

end FairDivision.FE
