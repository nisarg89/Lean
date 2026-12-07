import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalFaceCoverage
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalResidualScaling
import FairDivision.Computation.Optimization.Flow.ResidualEF11

/-!
# Rational-input fixed-agent witness

Section 5 clears the denominators of its rational input table before the
small-perturbation argument. The integer theorem supplies an exact fair/fPO
allocation supported on a rational comparison face. Positive scaling then
transfers both final properties back to the original rational table.
This is a mathematical candidate-coverage result; it does not assert an
all-face enumerator, a rational LP algorithm, or a polynomial running time.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The exact fair/fPO rational-input witness appears in the finite-search
region associated with any sufficiently small rational perturbation of the
cleared integer table. -/
theorem exists_rational_input_fair_fpo_residual_on_rational_face
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (V : ℕ)
    (hv : ∀ i g, |rationalTableNum v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℚ)
    (η : ℝ) (rho : ℚ) (gamma : ℝ)
    (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hclose : ∀ i g,
      |(w i g : ℝ) - (rationalTableNum v i g : ℝ)| ≤ η)
    (hrhoUpper : (n : ℝ) * (rho : ℝ) < 1)
    (hbase :
      (n : ℝ) * (2 * (rho : ℝ) *
        valueL1Bound (fun i g => (w i g : ℝ))) <
        gamma * (1 / (n : ℝ) - (rho : ℝ)) -
          4 * (rho : ℝ) * valueL1Bound (fun i g => (w i g : ℝ)))
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * η < 1)
    (hparetoSmall : 2 * (m : ℝ) * η <
      (rho : ℝ) * (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
          (n + 1))) : ℚ) : ℝ))
    (anchor : Fin n) :
    ∃ A : BalancedAllocation n m,
      ∃ β ζ : Fin n → ℚ,
        (∀ i, rho ≤ β i) ∧
        (∑ i : Fin n, β i) = 1 ∧
        ζ anchor = 0 ∧
        (∀ i, |ζ i| ≤ 2 * ((V + 1 : ℕ) : ℚ)) ∧
        A.1 ∈ supportedAssignments
          (realMaximizingAgents w
            (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ))) ∧
        (∀ i j : Fin n,
          fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j ≤ 0) ∧
        IsEF11 (additiveAsBundleValue (fun i g => (v i g : ℝ))) A.1 ∧
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 := by
  obtain ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox, hsupport, hfpoInt, hresInt⟩ :=
    exists_rational_face_exact_fair_fpo_of_small_perturbation
      hn hmn (rationalTableNum v) V hv w η rho gamma
      hη hηone hrho hgamma hclose hrhoUpper hbase
      hfairSmall hparetoSmall anchor
  have hD : (0 : ℝ) < rationalTableDen v := by
    exact_mod_cast rationalTableDen_pos v
  have hresRat : ∀ i j : Fin n,
      fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
    intro i j
    have h := hresInt i j
    rw [rationalTableNum_fairnessResidual hn hmn v A i j] at h
    exact nonpos_of_mul_nonpos_right h hD
  have hefInt :
      IsEF11 (additiveAsBundleValue
        (fun i g => (rationalTableNum v i g : ℝ))) A.1 :=
    ef11_of_fairnessResidual_nonpos hn hmn
      (fun i g => (rationalTableNum v i g : ℝ)) A hresInt
  have hefRat := (rationalTableNum_ef11_iff v A.1).mp hefInt
  have hfpoRat := (rationalTableNum_constrainedFPO_iff v A.1).mp hfpoInt
  exact ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox, hsupport,
    hresRat, hefRat, hfpoRat⟩


/-- The exact fair/fPO rational-input witness appears in the finite-search
region associated with any sufficiently small rational perturbation of the
cleared integer table. -/
theorem exists_rational_input_fair_fpo_on_rational_face
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (V : ℕ)
    (hv : ∀ i g, |rationalTableNum v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℚ)
    (η : ℝ) (rho : ℚ) (gamma : ℝ)
    (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hclose : ∀ i g,
      |(w i g : ℝ) - (rationalTableNum v i g : ℝ)| ≤ η)
    (hrhoUpper : (n : ℝ) * (rho : ℝ) < 1)
    (hbase :
      (n : ℝ) * (2 * (rho : ℝ) *
        valueL1Bound (fun i g => (w i g : ℝ))) <
        gamma * (1 / (n : ℝ) - (rho : ℝ)) -
          4 * (rho : ℝ) * valueL1Bound (fun i g => (w i g : ℝ)))
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * η < 1)
    (hparetoSmall : 2 * (m : ℝ) * η <
      (rho : ℝ) * (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
          (n + 1))) : ℚ) : ℝ))
    (anchor : Fin n) :
    ∃ A : BalancedAllocation n m,
      ∃ β ζ : Fin n → ℚ,
        (∀ i, rho ≤ β i) ∧
        (∑ i : Fin n, β i) = 1 ∧
        ζ anchor = 0 ∧
        (∀ i, |ζ i| ≤ 2 * ((V + 1 : ℕ) : ℚ)) ∧
        A.1 ∈ supportedAssignments
          (realMaximizingAgents w
            (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ))) ∧
        IsEF11 (additiveAsBundleValue (fun i g => (v i g : ℝ))) A.1 ∧
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 := by
  obtain ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox, hsupport,
      _, hefRat, hfpoRat⟩ :=
    exists_rational_input_fair_fpo_residual_on_rational_face
      hn hmn v V hv w η rho gamma hη hηone hrho hgamma hclose
      hrhoUpper hbase hfairSmall hparetoSmall anchor
  exact ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox, hsupport,
    hefRat, hfpoRat⟩

end FairDivision.FE
