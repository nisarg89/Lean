import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentPerturbationRecovery
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentSupportedChoice
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealArgmaxFewTies

/-!
# The exact fixed-agent witness occurs in a support family

The quantitative KKM allocation has a positive welfare-weight vector and
an optimal balanced dual. Complementary slackness places it among the
itemwise maximizing-recipient assignments at the corresponding
weight/potential point. This is the coverage bridge needed by the
finite arrangement search; enumerating all faces and charging its bit
cost remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The two independently developed argmax definitions agree for rational
item values. -/
theorem supportedRecipients_eq_realMaximizingAgents {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ) (g : Fin m) :
    supportedRecipients (fun i h => (w i h : ℝ)) α ξ g =
      realMaximizingAgents w α ξ g := by
  classical
  simp only [supportedRecipients, realMaximizingAgents, adjustedValue]
  rfl

/-- The exact fair and fPO allocation recovered from a small rational
perturbation belongs to one itemwise support family, with strictly
positive weights. -/
theorem exists_supported_exact_fair_fpo_of_small_perturbation
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℚ)
    (η rho gamma : ℝ)
    (hη : 0 ≤ η) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hclose : ∀ i g, |(w i g : ℝ) - (v i g : ℝ)| ≤ η)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hbase :
      (n : ℝ) * (2 * rho * valueL1Bound (fun i g => (w i g : ℝ))) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound (fun i g => (w i g : ℝ)))
    (hfairSmall : gamma + 2 * ((m : ℝ) + 1) * η < 1)
    (hparetoSmall : 2 * (m : ℝ) * η <
      rho * (((1 / (((n + 1).factorial : ℚ) *
        ((n + 1) * (2 * (m * V) + 1) ^ 2 + 1 : ℕ) ^
          (n + 1))) : ℚ) : ℝ)) :
    ∃ A : BalancedAllocation n m,
      ∃ α ξ : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) ∧
        IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 ∧
        ∀ i j : Fin n,
          fairnessResidual hn hmn
            (fun a g => (v a g : ℝ)) A i j ≤ 0 := by
  obtain ⟨A, α, hα, hαsum, hmax, hfair⟩ :=
    exists_approx_fair_weighted_at_rho hn hmn
      (fun i g => (w i g : ℝ)) rho gamma
      hrho hgamma hrhoUpper hbase
  obtain ⟨ξ, hsupportReal⟩ :=
    weighted_max_mem_supportedAssignments hn
      (fun i g => (w i g : ℝ)) α A.1 A.2 hmax
  have hsupport :
      A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) := by
    have hsets :
        supportedRecipients (fun i g => (w i g : ℝ)) α ξ =
          realMaximizingAgents w α ξ := by
      funext g
      exact supportedRecipients_eq_realMaximizingAgents w α ξ g
    simpa only [hsets] using hsupportReal
  have hfpo : IsConstrainedFPO (fun i g => (v i g : ℝ)) A.1 :=
    fpo_of_perturbed_integer_welfare_max hn v V hv
      (fun i g => (w i g : ℝ)) α A.1 A.2
      rho η hη hrho hclose hα hαsum hparetoSmall hmax
  refine ⟨A, α, ξ, hα, hαsum, hsupport, hfpo, ?_⟩
  intro i j
  have hclose' : ∀ a g, |(v a g : ℝ) - (w a g : ℝ)| ≤ η := by
    intro a g
    simpa only [abs_sub_comm] using hclose a g
  have hbound := fairnessResidual_le_perturbed hn hmn
    (fun a g => (v a g : ℝ)) (fun a g => (w a g : ℝ))
    η hη hclose' A i j
  have hlt : fairnessResidual hn hmn
      (fun a g => (v a g : ℝ)) A i j < 1 := by
    linarith [hfair i j]
  exact integer_fairnessResidual_nonpos_of_lt_one hn hmn v A i j hlt

end FairDivision.FE
