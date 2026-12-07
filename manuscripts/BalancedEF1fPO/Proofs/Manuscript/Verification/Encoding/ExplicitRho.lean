import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.QuantitativeWitness

/-!
# A concrete weight floor for the fixed-agent FE search

The analytic Section 3 KKM proof is formulated with the uniform
`valueL1Bound` of the valuation table. This conservative explicit floor
makes its zero-perturbation boundary inequality strict. It is a rational
expression when valuations and the fairness tolerance are rational.
The proof here does not yet certify a binary encoding-length bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A conservative positive baseline for the KKM welfare weights. -/
noncomputable def explicitRho (n : ℕ) (gamma V : ℝ) : ℝ :=
  gamma / (4 * (n : ℝ) * (gamma + (2 * (n : ℝ) + 4) * V + 1))

/-- The explicit baseline satisfies both positivity and the strict KKM
boundary inequality used by the parameterized exact witness theorem. -/
theorem explicitRho_margin {n : ℕ} (hn : 0 < n)
    (gamma V : ℝ) (hgamma : 0 < gamma) (hV : 0 ≤ V) :
    0 < explicitRho n gamma V ∧
    (n : ℝ) * explicitRho n gamma V < 1 ∧
    (n : ℝ) * (2 * explicitRho n gamma V * V) <
      gamma * (1 / (n : ℝ) - explicitRho n gamma V) -
        4 * explicitRho n gamma V * V := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let C : ℝ := gamma + (2 * (n : ℝ) + 4) * V + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCgamma : gamma < C := by
    dsimp [C]
    have hnv : 0 ≤ (2 * (n : ℝ) + 4) * V := by positivity
    linarith
  let rho : ℝ := explicitRho n gamma V
  have hrho : 0 < rho := by
    dsimp [rho, explicitRho]
    positivity
  have hnRhoEq : (n : ℝ) * rho = gamma / (4 * C) := by
    dsimp [rho, explicitRho, C]
    field_simp [ne_of_gt hnR, ne_of_gt hC]
  have hnRho : (n : ℝ) * rho < 1 := by
    rw [hnRhoEq]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * C)).2
    linarith
  have hrhoC : rho * C = gamma / (4 * (n : ℝ)) := by
    dsimp [rho, explicitRho, C]
    field_simp [ne_of_gt hnR, ne_of_gt hC]
  have hsmall : rho * (gamma + (2 * (n : ℝ) + 4) * V) <
      gamma * (1 / (n : ℝ)) := by
    have hleft : rho * (gamma + (2 * (n : ℝ) + 4) * V) <
        rho * C := by
      dsimp [C]
      nlinarith
    have hright : gamma / (4 * (n : ℝ)) <
        gamma * (1 / (n : ℝ)) := by
      have hγn : 0 < gamma / (n : ℝ) := div_pos hgamma hnR
      have heq : gamma / (4 * (n : ℝ)) =
          (gamma / (n : ℝ)) / 4 := by ring
      rw [heq]
      rw [show gamma * (1 / (n : ℝ)) = gamma / (n : ℝ) by ring]
      linarith
    exact hleft.trans (hrhoC.symm ▸ hright)
  refine ⟨hrho, hnRho, ?_⟩
  dsimp [rho] at *
  nlinarith [hsmall]

/-- Quantitative FE witness with a concrete prescribed weight floor. -/
theorem exists_approx_fair_weighted_explicit_rho {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ A : BalancedAllocation n m,
      ∃ α : Fin n → ℝ,
        (∀ i, explicitRho n gamma (valueL1Bound v) ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        (∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
          weightedWelfare v α x ≤
            weightedWelfare v α (integralFractional A.1)) ∧
        (∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ gamma) := by
  have hmargin := explicitRho_margin hn gamma (valueL1Bound v)
    hgamma (valueL1Bound_nonneg v)
  exact exists_approx_fair_weighted_at_rho hn hmn v
    (explicitRho n gamma (valueL1Bound v)) gamma
    hmargin.1 hgamma hmargin.2.1 hmargin.2.2

end FairDivision.FE
