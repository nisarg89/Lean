import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceBasisGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormObjectiveSearch
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalStandardFormTransfer
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceRealPoint

/-!
# The paper's positive optimal utility gain

Reuse the existing exact finite-basis optimizer to obtain an attained optimum
of the bounded utility LP, then apply the manuscript's optimal-basic/Cramer
argument. The optimizer is used only in this existence proof; the Section 5
algorithm does not enumerate the utility-space columns or bases.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The finite utility LP is bounded exactly because its allocation weights
sum to one and its gain coordinates are utility differences. -/
theorem utilitySpace_feasible_coordinate_le {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i,|u j i|≤(U : ℤ)) (hbase : ∀ i,|base i|≤(U : ℤ))
    (x : Fin (c+n) → ℚ)
    (hx : StandardFeasible ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) x) (j : Fin (c+n)) :
    x j ≤ max 1 (2*(U : ℚ)) := by
  have hNorm := congrFun hx.2 (Fin.last n)
  rw [utilitySpaceMatrix_normalization_row] at hNorm
  have hLast : Fin.last n = Fin.natAdd n (0 : Fin 1) := by apply Fin.ext;rfl
  rw [hLast] at hNorm
  simp only [utilitySpaceRhs,Fin.addCases_right,Int.cast_one] at hNorm
  induction j using Fin.addCases with
  | left k =>
    have hSingle := Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin c))) => hx.1 (Fin.castAdd n l))
      (Finset.mem_univ k)
    exact (hSingle.trans_eq hNorm).trans (le_max_left _ _)
  | right i =>
    have hRow := congrFun hx.2 (Fin.castAdd 1 i)
    rw [utilitySpaceMatrix_gain_row] at hRow
    simp only [utilitySpaceRhs,Fin.addCases_left,Int.cast_zero] at hRow
    have hEntry (k : Fin c) : ((u k i-base i : ℤ) : ℚ) ≤ 2*(U : ℚ) := by
      have hU := (abs_le.mp (hu k i)).2
      have hBase := (abs_le.mp (hbase i)).1
      have hInt : u k i-base i ≤ 2*(U : ℤ) := by omega
      exact_mod_cast hInt
    have hSum : (∑ k : Fin c,((u k i-base i : ℤ) : ℚ)*x (Fin.castAdd n k)) ≤ 2*(U : ℚ) := by
      calc
        _ ≤ ∑ k : Fin c,2*(U : ℚ)*x (Fin.castAdd n k) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hEntry k) (hx.1 _))
        _ = 2*(U : ℚ) := by rw [←Finset.mul_sum,hNorm,mul_one]
    exact (by linarith : x (Fin.natAdd c i) ≤ 2*(U : ℚ)).trans (le_max_right _ _)

/-- Attainment is supplied by the existing exact LP basis optimizer. -/
theorem utilitySpace_has_positive_optimum {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i,|u j i|≤(U : ℤ)) (hbase : ∀ i,|base i|≤(U : ℤ))
    (y : Fin (c+n) → ℚ)
    (hy : StandardFeasible ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) y)
    (hyPos : 0<standardObjective utilitySpaceCost y) :
    ∃ x,IsOptimalStandardSolution ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost x ∧
      0<standardObjective utilitySpaceCost x := by
  let A := (utilitySpaceMatrix u base).map (Int.castRingHom ℚ)
  let b : Fin (n + 1) → ℚ := fun i => (utilitySpaceRhs i : ℚ)
  have hc := utilitySpace_columns_pos_of_feasible u base y hy
  have hSpan := utilitySpaceMatrix_span_eq_top u base ⟨0,hc⟩
  have hBound := utilitySpace_feasible_coordinate_le u base U hu hbase
  obtain ⟨x,hSearch,hx,hGe⟩ := standardBasisObjectiveSearch_ge_of_bounded
    A b utilitySpaceCost hSpan y hy (max 1 (2*(U : ℚ))) hBound
  refine ⟨x,⟨hx,?_⟩,lt_of_lt_of_le hyPos hGe⟩
  intro z hz
  obtain ⟨x',hSearch',hx',hGe'⟩ := standardBasisObjectiveSearch_ge_of_bounded
    A b utilitySpaceCost hSpan z hz (max 1 (2*(U : ℚ))) hBound
  have hEq : x'=x := Option.some.inj (hSearch'.symm.trans hSearch)
  simpa [hEq] using hGe'

/-- Positive real feasibility yields the exact paper gain at an optimal
basic rational point of this SAME utility LP. -/
theorem positive_utilitySpace_real_gain_ge_paper {n c : ℕ}
    (u : Fin c → Fin n → ℤ) (base : Fin n → ℤ) (U : ℕ)
    (hu : ∀ j i,|u j i|≤(U : ℤ)) (hbase : ∀ i,|base i|≤(U : ℤ))
    (x : Fin (c+n) → ℝ) (hx : ∀ j,0≤x j)
    (hEq : (((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).mulVec x =
      fun i => ((utilitySpaceRhs i : ℚ) : ℝ))
    (hPos : 0<∑ j : Fin (c+n),(utilitySpaceCost j : ℝ)*x j) :
    ∃ y,IsOptimalStandardSolution ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
      (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost y ∧
      IsBasicStandardSolution ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ)) y ∧
      1/((n+1).factorial : ℚ)/(2*U+1 : ℚ)^(n+1) ≤ standardObjective utilitySpaceCost y := by
  obtain ⟨y,hy,hyPos⟩ := rational_positive_standard_of_real
    ((utilitySpaceMatrix u base).map (Int.castRingHom ℚ))
    (fun i => (utilitySpaceRhs i : ℚ)) utilitySpaceCost x hx hEq hPos
  exact positive_utilitySpace_optimum_gain_ge_paper u base U hu hbase
    (utilitySpace_has_positive_optimum u base U hu hbase y hy hyPos)

end FairDivision.FE
