import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentRationalInputWitness
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentRationalParameters
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalCandidates
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling

/-!
# A rational face witness for any sufficiently nearby table

The search coverage proof needs only the quantitative nearby bound. It does not
need the specific implementation of the perturbation routine. This lemma
separates the manuscript's mathematical witness from the choice of executable
perturbation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Any rational perturbation inside the explicit margin has an exact fair,
constrained-fPO witness represented by one boxed comparison face. -/
theorem exists_fixedAgentNearbyRationalFaceWitness
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v w : Fin n → Fin m → ℚ) (anchor : Fin n)
    (hnear : ∀ i g,
      |w i g - (rationalTableNum v i g : ℚ)| ≤
        fixedAgentEtaQ n m (rationalTableValueBound v)) :
    ∃ A : BalancedAllocation n m,
      ∃ β ζ : Fin n → ℚ,
        (∀ i, fixedAgentRhoQ n m (rationalTableValueBound v) ≤ β i) ∧
        (∑ i : Fin n, β i) = 1 ∧
        ζ anchor = 0 ∧
        (∀ i, |ζ i| ≤
          2 * (((rationalTableValueBound v + 1 : ℕ) : ℚ))) ∧
        A.1 ∈ supportedAssignments
          (realMaximizingAgents w
            (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ))) ∧
        (∀ i j : Fin n,
          fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j ≤ 0) ∧
        IsEF11 (additiveAsBundleValue (fun i g => (v i g : ℝ))) A.1 ∧
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 := by
  let V := rationalTableValueBound v
  let vint := rationalTableNum v
  let eta := fixedAgentEtaQ n m V
  let rho := fixedAgentRhoQ n m V
  have hv : ∀ i g, |vint i g| ≤ (V : ℤ) :=
    rationalTableNum_abs_le_bound v
  have hetaR : (0 : ℝ) ≤ (eta : ℝ) := by
    exact_mod_cast (le_of_lt (fixedAgentEtaQ_pos (m := m) (V := V) hn))
  have hclose (i : Fin n) (g : Fin m) :
      |(w i g : ℝ) - (vint i g : ℝ)| ≤ (eta : ℝ) := by
    exact_mod_cast hnear i g
  let M : ℝ := (n : ℝ) * (m : ℝ) * ((V : ℝ) + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : valueL1Bound (fun i g => (w i g : ℝ)) ≤ M := by
    exact valueL1Bound_perturbed_integer_le vint V hv
      (fun i g => (w i g : ℝ)) (eta : ℝ)
      (fixedAgentEtaQ_le_one hn) hclose
  obtain ⟨hrhoR, hrhoUpper, hbase⟩ :=
    explicitRho_margin_of_valueL1Bound_le hn
      (fun i g => (w i g : ℝ)) (1 / 4 : ℝ) M
      (by norm_num) hM hbound
  have hrho : 0 < rho := by
    have h : (0 : ℝ) < (rho : ℝ) := by
      simpa [rho, fixedAgentRhoQ_cast, M] using hrhoR
    exact_mod_cast h
  have hupper : (n : ℝ) * (rho : ℝ) < 1 := by
    simpa [rho, fixedAgentRhoQ_cast, M] using hrhoUpper
  have hbase' :
      (n : ℝ) * (2 * (rho : ℝ) *
        valueL1Bound (fun i g => (w i g : ℝ))) <
      (1 / 4 : ℝ) * (1 / (n : ℝ) - (rho : ℝ)) -
        4 * (rho : ℝ) *
          valueL1Bound (fun i g => (w i g : ℝ)) := by
    simpa [rho, fixedAgentRhoQ_cast, M] using hbase
  obtain ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox,
    hsupport, hresidual, hfair, hfpo⟩ :=
    exists_rational_input_fair_fpo_residual_on_rational_face
      hn hmn v V hv w (eta : ℝ) rho (1 / 4 : ℝ)
      hetaR (fixedAgentEtaQ_le_one hn) hrho (by norm_num)
      hclose hupper hbase'
      (fixedAgentEtaQ_fair_margin hn)
      (by simpa [rho, fixedAgentRhoQ_cast, M, eta] using
        (fixedAgentEtaQ_pareto_margin (m := m) (V := V) hn))
      anchor
  exact ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox,
    hsupport, hresidual, hfair, hfpo⟩

/-- The exact face enumeration contains that witness for every nearby table. -/
theorem exists_fixedAgentNearbyEnumeratedWitness
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v w : Fin n → Fin m → ℚ) (anchor : Fin n)
    (hnear : ∀ i g,
      |w i g - (rationalTableNum v i g : ℚ)| ≤
        fixedAgentEtaQ n m (rationalTableValueBound v)) :
    ∃ A : BalancedAllocation n m,
      A.1 ∈ fixedAgentFaceCandidateAssignments w anchor
        (2 * (((rationalTableValueBound v + 1 : ℕ) : ℚ))) ∧
      (∀ i j : Fin n,
        fairnessResidual hn hmn (fun a g => (v a g : ℝ)) A i j ≤ 0) ∧
      IsEF11 (additiveAsBundleValue (fun i g => (v i g : ℝ))) A.1 ∧
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 := by
  let V := rationalTableValueBound v
  obtain ⟨A, β, ζ, hβ, hsum, hanchor, hbox,
    hsupport, hresidual, hfair, hfpo⟩ :=
    exists_fixedAgentNearbyRationalFaceWitness hn hmn v w anchor hnear
  have hrho : 0 < fixedAgentRhoQ n m V := by
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    unfold fixedAgentRhoQ
    positivity
  have hβpos : ∀ i, 0 < β i := fun i => lt_of_lt_of_le hrho (hβ i)
  have hmem :=
    mem_fixedAgentFaceCandidateAssignments_of_rational_witness
      w anchor (2 * (((V + 1 : ℕ) : ℚ)))
      β ζ hβpos hsum hanchor hbox A.1 hsupport
  exact ⟨A, hmem, hresidual, hfair, hfpo⟩

end FairDivision.FE
