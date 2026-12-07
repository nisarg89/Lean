import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalComparisonFace

/-!
# Rational weak rows for the bounded fixed-agent comparison region

The rows express the positive weight floor, weight sum one, and the
anchored potential box as rational weak linear inequalities. This is the
bounded region used in the manuscript's Section 5 face enumeration.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Weak-inequality rows for the normalized weight simplex and bounded
anchored potentials. The Boolean flag selects the two directions of an
equality or absolute-value bound. -/
abbrev ComparisonBoxRow (n : ℕ) (anchor : Fin n) :=
  (Fin n) ⊕ (Bool ⊕ ({i : Fin n // i ≠ anchor} × Bool))

/-- Coefficients of the rational bounded-search region. -/
def comparisonBoxMatrix {n : ℕ} (anchor : Fin n) :
    ComparisonBoxRow n anchor → ComparisonEquationColumn n anchor → ℚ
  | .inl i, col => if col = Sum.inl i then 1 else 0
  | .inr (.inl false), .inl _ => 1
  | .inr (.inl false), .inr _ => 0
  | .inr (.inl true), .inl _ => -1
  | .inr (.inl true), .inr _ => 0
  | .inr (.inr (i, false)), col =>
      if col = Sum.inr i then 1 else 0
  | .inr (.inr (i, true)), col =>
      if col = Sum.inr i then -1 else 0

/-- Rational right-hand sides for weight floor `rho` and potential radius
`R`. -/
def comparisonBoxRightHandSide {n : ℕ} (anchor : Fin n)
    (rho R : ℚ) : ComparisonBoxRow n anchor → ℚ
  | .inl _ => rho
  | .inr (.inl false) => 1
  | .inr (.inl true) => -1
  | .inr (.inr _) => -R

/-- Every point of the normalized positive-weight, anchored potential box
satisfies the corresponding real weak linear system. -/
theorem comparisonBox_real_feasible {n : ℕ} (anchor : Fin n)
    (rho R : ℚ) (α ξ : Fin n → ℝ)
    (hfloor : ∀ i, (rho : ℝ) ≤ α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    ∀ row : ComparisonBoxRow n anchor,
      (comparisonBoxRightHandSide anchor rho R row : ℝ) ≤
        ∑ col : ComparisonEquationColumn n anchor,
          (comparisonBoxMatrix anchor row col : ℝ) *
            anchoredRealComparisonPoint anchor α ξ col := by
  classical
  intro row
  rcases row with i | flag | ⟨i, flag⟩
  · simpa [comparisonBoxRightHandSide, comparisonBoxMatrix,
      anchoredRealComparisonPoint, apply_ite, ite_mul, Fintype.sum_ite_eq'] using hfloor i
  · cases flag
    · simpa [comparisonBoxRightHandSide, comparisonBoxMatrix,
        anchoredRealComparisonPoint, Fintype.sum_sum_type] using
        (le_of_eq hsum.symm : (1 : ℝ) ≤ ∑ i : Fin n, α i)
    · have hneg : (-1 : ℝ) ≤ -∑ i : Fin n, α i := by
        simpa [hsum]
      simpa [comparisonBoxRightHandSide, comparisonBoxMatrix,
        anchoredRealComparisonPoint, Fintype.sum_sum_type,
        Finset.sum_neg_distrib] using hneg
  · cases flag
    · have hlo := (abs_le.mp (hbox i.1)).1
      have hbound : -(R : ℝ) ≤ ξ i.1 - ξ anchor := by
        rw [hanchor]
        simpa using hlo
      simpa [comparisonBoxRightHandSide, comparisonBoxMatrix,
        anchoredRealComparisonPoint, apply_ite, ite_mul, Fintype.sum_ite_eq'] using hbound
    · have hhi := (abs_le.mp (hbox i.1)).2
      have hbound : -(R : ℝ) ≤ -(ξ i.1 - ξ anchor) := by
        rw [hanchor]
        linarith
      simpa [comparisonBoxRightHandSide, comparisonBoxMatrix,
        anchoredRealComparisonPoint, apply_ite, ite_mul, Fintype.sum_ite_eq'] using hbound

/-- Every real comparison face that meets the manuscript's rational
normalized box also has a rational point in that same face and box. -/
theorem exists_rational_boxed_comparison_face {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n)
    (rho R : ℚ) (α ξ : Fin n → ℝ)
    (hfloor : ∀ i, (rho : ℝ) ≤ α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    ∃ β ζ : Fin n → ℚ,
      (∀ i, rho ≤ β i) ∧
      (∑ i : Fin n, β i) = 1 ∧
      ζ anchor = 0 ∧
      (∀ i, |ζ i| ≤ R) ∧
      comparisonFaceSign v α ξ =
        comparisonFaceSign v
          (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) := by
  classical
  obtain ⟨y, hface, hy⟩ :=
    exists_rational_comparison_face_in_weak_region v anchor
      (comparisonBoxMatrix anchor)
      (comparisonBoxRightHandSide anchor rho R)
      α ξ (comparisonBox_real_feasible anchor rho R α ξ
        hfloor hsum hanchor hbox)
  let β : Fin n → ℚ := fun i => y (Sum.inl i)
  let ζ : Fin n → ℚ := comparisonPotential anchor y
  have hfloor' : ∀ i, rho ≤ β i := by
    intro i
    have hi := hy (Sum.inl i)
    simpa [comparisonBoxMatrix, comparisonBoxRightHandSide,
      β, apply_ite, ite_mul, Fintype.sum_ite_eq'] using hi
  have hsum' : (∑ i : Fin n, β i) = 1 := by
    have hlo := hy (Sum.inr (Sum.inl false))
    have hhi := hy (Sum.inr (Sum.inl true))
    simp [comparisonBoxMatrix, comparisonBoxRightHandSide,
      β, Fintype.sum_sum_type, Finset.sum_neg_distrib] at hlo hhi
    linarith
  have hanchor' : ζ anchor = 0 := by
    simp [ζ, comparisonPotential]
  have hbox' : ∀ i, |ζ i| ≤ R := by
    intro i
    by_cases hi : i = anchor
    · subst i
      rw [hanchor']
      have hR : (0 : ℚ) ≤ R := by
        have hreal := hbox anchor
        rw [hanchor] at hreal
        have hRreal : (0 : ℝ) ≤ (R : ℝ) := by simpa using hreal
        exact_mod_cast hRreal
      simpa using hR
    · let j : {k : Fin n // k ≠ anchor} := ⟨i, hi⟩
      have hlo := hy (Sum.inr (Sum.inr (j, false)))
      have hhi := hy (Sum.inr (Sum.inr (j, true)))
      simp [comparisonBoxMatrix, comparisonBoxRightHandSide,
        ζ, comparisonPotential, hi, j, ite_mul] at hlo hhi
      have hz : ζ i = y (Sum.inr j) := by
        simp [ζ, comparisonPotential, hi, j]
      rw [hz]
      exact abs_le.mpr ⟨hlo, hhi⟩
  refine ⟨β, ζ, hfloor', hsum', hanchor', hbox', ?_⟩
  exact hface

end FairDivision.FE
