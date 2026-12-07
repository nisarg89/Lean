import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ExplicitRho

/-!
# Uniform parameters for the fixed-agent perturbation argument

The welfare-weight floor is selected before the nearby generic valuation
is chosen. A uniform bound on the perturbed value table makes that choice
valid for every table in the allowed perturbation box.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- An entrywise bound gives the finite-table bound used by the KKM frame. -/
theorem valueL1Bound_le_card_mul {n m : ℕ}
    (w : Fin n → Fin m → ℝ) (U : ℝ)
    (hU : ∀ i g, |w i g| ≤ U) :
    valueL1Bound w ≤ (n : ℝ) * (m : ℝ) * U := by
  unfold valueL1Bound
  calc
    (∑ i : Fin n, ∑ g : Fin m, |w i g|) ≤
        ∑ i : Fin n, ∑ _g : Fin m, U := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro g _
      exact hU i g
    _ = (n : ℝ) * (m : ℝ) * U := by
      simp [nsmul_eq_mul, mul_assoc]

/-- Every nearby table to bounded integer values has a uniform norm bound. -/
theorem valueL1Bound_perturbed_integer_le {n m : ℕ}
    (v : Fin n → Fin m → ℤ) (V : ℕ)
    (hv : ∀ i g, |v i g| ≤ (V : ℤ))
    (w : Fin n → Fin m → ℝ) (η : ℝ)
    (hη : η ≤ 1)
    (hclose : ∀ i g, |w i g - (v i g : ℝ)| ≤ η) :
    valueL1Bound w ≤ (n : ℝ) * (m : ℝ) * ((V : ℝ) + 1) := by
  apply valueL1Bound_le_card_mul
  intro i g
  have htriangle : |w i g| ≤
      |w i g - (v i g : ℝ)| + |(v i g : ℝ)| := by
    convert abs_add_le (w i g - (v i g : ℝ)) (v i g : ℝ) using 1 <;> ring
  have hvR : |(v i g : ℝ)| ≤ (V : ℝ) := by
    exact_mod_cast hv i g
  linarith [hclose i g]

/-- The explicit weight floor remains valid when the actual valuation norm
is below the preselected common bound. -/
theorem explicitRho_margin_of_valueL1Bound_le {n m : ℕ}
    (hn : 0 < n) (w : Fin n → Fin m → ℝ)
    (gamma M : ℝ) (hgamma : 0 < gamma) (hMnonneg : 0 ≤ M)
    (hbound : valueL1Bound w ≤ M) :
    let rho := explicitRho n gamma M
    0 < rho ∧ (n : ℝ) * rho < 1 ∧
      (n : ℝ) * (2 * rho * valueL1Bound w) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound w := by
  dsimp
  obtain ⟨hrho, hrhoUpper, hmargin⟩ :=
    explicitRho_margin hn gamma M hgamma hMnonneg
  refine ⟨hrho, hrhoUpper, ?_⟩
  have hfactor : 0 ≤ (2 * (n : ℝ) + 4) * explicitRho n gamma M := by
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hbound hfactor
  nlinarith

end FairDivision.FE
