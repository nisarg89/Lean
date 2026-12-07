import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentBoxedCandidateCoverage
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonBoxRows
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonFaceSupport

/-!
# The fixed-agent witness lies on a rational comparison face

The manuscript searches rational arrangement faces of a normalized weight
and row-potential box. The mathematical KKM witness initially has real
supporting coordinates. The Farkas rational-face transfer, together with
sign-face constancy of maximizing-recipient sets, replaces those coordinates
by rational ones without changing any supported assignment or the fairness
and efficiency properties of the allocation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Every real supported witness with a rational weight floor and singleton
bound has an equivalent rational support point inside the same search box. -/
theorem exists_rational_boxed_supported_witness {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ)
    (rho U : ℚ) (hrho : 0 ≤ rho)
    (hU : ∀ i g, |(w i g : ℝ)| ≤ (U : ℝ))
    (anchor : Fin n) (P : BalancedAllocation n m → Prop)
    (hwitness : ∃ A : BalancedAllocation n m,
      ∃ α ξ : Fin n → ℝ,
        (∀ i, (rho : ℝ) ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) ∧
        P A) :
    ∃ A : BalancedAllocation n m,
      ∃ β ζ : Fin n → ℚ,
        (∀ i, rho ≤ β i) ∧
        (∑ i : Fin n, β i) = 1 ∧
        ζ anchor = 0 ∧
        (∀ i, |ζ i| ≤ 2 * U) ∧
        A.1 ∈ supportedAssignments
          (realMaximizingAgents w
            (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ))) ∧
        P A := by
  have hrhoR : (0 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho
  obtain ⟨A, α, ξ, hfloor, hsum, hanchor, hbox, hsupport, hP⟩ :=
    exists_boxed_supported_witness hn hmn w
      (rho : ℝ) (U : ℝ) hrhoR hU anchor P hwitness
  have hboxR : ∀ i, |ξ i| ≤ ((2 * U : ℚ) : ℝ) := by
    intro i
    simpa only [Rat.cast_mul, Rat.cast_ofNat] using hbox i
  obtain ⟨β, ζ, hβ, hβsum, hζanchor, hζbox, hface⟩ :=
    exists_rational_boxed_comparison_face w anchor rho (2 * U)
      α ξ hfloor hsum hanchor hboxR
  have hsets : realMaximizingAgents w α ξ =
      realMaximizingAgents w
        (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) := by
    funext g
    exact realMaximizingAgents_eq_of_comparisonFaceSign_eq
      w α ξ (fun i => (β i : ℝ)) (fun i => (ζ i : ℝ)) hface g
  refine ⟨A, β, ζ, hβ, hβsum, hζanchor, hζbox, ?_, hP⟩
  simpa only [hsets] using hsupport


/-- The manuscript's quantitative integer-table witness is fair and fPO for
the original values and occurs on a rational comparison face inside the
bounded normalized search region. -/
theorem exists_rational_face_exact_fair_fpo_of_small_perturbation
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℚ)
    (η : ℝ) (rho : ℚ) (gamma : ℝ)
    (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hclose : ∀ i g, |(w i g : ℝ) - (v i g : ℝ)| ≤ η)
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
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
        ∀ i j : Fin n,
          fairnessResidual hn hmn
            (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  have hrhoR : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast hrho
  have hU : ∀ i g, |(w i g : ℝ)| ≤ (((V + 1 : ℕ) : ℚ) : ℝ) := by
    intro i g
    have h := perturbedIntegerSingleton_abs_le v w V hv η hηone hclose i g
    simpa only [Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using h
  have hwitness :=
    exists_supported_exact_fair_fpo_of_small_perturbation
      hn hmn v V hv w η (rho : ℝ) gamma
      hη hrhoR hgamma hclose hrhoUpper hbase
      hfairSmall hparetoSmall
  exact exists_rational_boxed_supported_witness
    hn hmn w rho ((V + 1 : ℕ) : ℚ) (le_of_lt hrho)
    hU anchor
    (fun A => IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
      ∀ i j : Fin n, fairnessResidual hn hmn
        (fun a g => (v a g : ℝ)) A i j ≤ 0)
    hwitness

end FairDivision.FE
